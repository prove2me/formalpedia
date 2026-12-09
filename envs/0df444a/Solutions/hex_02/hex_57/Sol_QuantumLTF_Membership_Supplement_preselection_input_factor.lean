-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.preselection_input_factor
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T16:20:03.605059+00:00
-- url     : https://prove2.me/submissions/594d8b30-064c-4900-9ce5-04a83a6c5fee

import Mathlib
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_d4.hex_79.Def_QuantumLTF_Membership_Supplement_dirAmp
import Definitions.hex_47.hex_25.Def_QuantumLTF_Membership_splitReg
import Theorems.hex_ba.hex_64.Thm_QuantumLTF_Membership_Supplement_active_direction_amplitude_factor

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1500000

open QAlgorithms QuantumLTF.Membership QuantumLTF.Membership.Supplement HKOT23

theorem solution {n a b m k extra : ℕ} (P : PureTomography b m)
    (w : EuclideanSpace ℝ (Fin n)) (hw : ‖w‖=1) (hn : n ≤ 2^b) :
    let s := a+b
    let N := (m+k)*s
    let high (j : Fin m) (i : Fin a) : Fin (N+extra) :=
      (finProdFinEquiv ((j.castAdd k),(i.castAdd b))).castAdd extra
    let low (j : Fin m) (i : Fin b) : Fin (N+extra) :=
      (finProdFinEquiv ((j.castAdd k),Fin.natAdd a i)).castAdd extra
    let seed (i : Fin P.seedBits) : Fin (P.seedBits+m*b+P.selectionAncillas) :=
      (i.castAdd (m*b)).castAdd P.selectionAncillas
    let sample (j : Fin m) (i : Fin b) : Fin (P.seedBits+m*b+P.selectionAncillas) :=
      (Fin.natAdd P.seedBits (finProdFinEquiv (j,i))).castAdd P.selectionAncillas
    let work (i : Fin P.selectionAncillas) : Fin (P.seedBits+m*b+P.selectionAncillas) :=
      Fin.natAdd (P.seedBits+m*b) i
    ∀ (sel : Fin (P.seedBits+m*b+P.selectionAncillas) ↪ Fin (N+extra))
      (dorm : Fin (k*s) ↪ Fin (N+extra)),
    (∀ j i, sel (sample j i) = low j i) →
    (∀ i, N ≤ (sel (seed i)).val) →
    (∀ i, N ≤ (sel (work i)).val) →
    (∀ j i, high j i ∉ Set.range sel ∧ high j i ∉ Set.range dorm) →
    (∀ i, (dorm i).val < N) →
    (∀ j : Fin k, ∀ i : Fin s, dorm (finProdFinEquiv (j,i)) =
      (finProdFinEquiv (Fin.natAdd m j,i)).castAdd extra) →
    (∀ i : Fin (N+extra), i.val < N →
      (∃ j h, i = high j h) ∨ (∃ j l, i = low j l) ∨ i ∈ Set.range dorm) →
    let u : EuclideanSpace ℂ (Qubits b) := WithLp.toLp 2 (dirAmp b w)
    let localInput : EuclideanSpace ℂ (Qubits (P.seedBits+m*b+P.selectionAncillas)) :=
      WithLp.toLp 2 fun z =>
        if (∀ i, z (seed i) = false) ∧ (∀ i, z (work i)=false) then
          ∏ j : Fin m, u (fun i => z (sample j i)) else 0
    ∀ y : Qubits (N+extra),
      (if ∀ i : Fin extra, y (Fin.natAdd N i)=false then
        ∏ j : Fin (m+k), dirAmp s w (splitReg (m+k) s (y ∘ Fin.castAdd extra) j)
        else 0) =
      if ∀ i, i ∉ Set.range sel → i ∉ Set.range dorm → y i = false then
        localInput (y ∘ sel) * (∏ j : Fin k, dirAmp s w (splitReg k s (y ∘ dorm) j)) else 0 := by
  classical
  intro s N high low seed sample work sel dorm hLow hSeed hWork hHigh hDorm hDread hCover u loc y
  let eZero := ∀ i : Fin extra, y (Fin.natAdd N i)=false
  let hZero := ∀ j i, y (high j i)=false
  let sZero := (∀ i, y (sel (seed i))=false) ∧ (∀ i, y (sel (work i))=false)
  let cZero := ∀ i, i ∉ Set.range sel → i ∉ Set.range dorm → y i=false
  have E : eZero ∧ hZero ↔ cZero ∧ sZero := by
    have eRead (i : Fin (N+extra)) (hi : N ≤ i.val) (H : eZero) : y i = false := by
      let j : Fin extra := ⟨i.val-N,by have := i.isLt; omega⟩
      have E : i = Fin.natAdd N j := by apply Fin.ext; change i.val=N+(i.val-N); omega
      rw [E]
      exact H j
    constructor
    · rintro ⟨he,hh⟩
      refine ⟨?_,fun i => eRead _ (hSeed i) he,fun i => eRead _ (hWork i) he⟩
      intro i hi hd
      by_cases h : i.val < N
      · rcases hCover i h with ⟨j,l,rfl⟩ | ⟨j,l,rfl⟩ | H
        · exact hh j l
        · exact False.elim (hi ⟨sample j l,hLow _ _⟩)
        · exact False.elim (hd H)
      · exact eRead i (Nat.le_of_not_lt h) he
    · rintro ⟨hc,hs⟩
      refine ⟨?_,fun j i => hc _ (hHigh j i).1 (hHigh j i).2⟩
      intro i
      have hD : Fin.natAdd N i ∉ Set.range dorm := by
        rintro ⟨j,h⟩
        have hh := congrArg Fin.val h
        have H := hDorm j
        change (dorm j).val=N+i.val at hh
        omega
      by_cases hsel : Fin.natAdd N i ∈ Set.range sel
      · obtain ⟨j,hj⟩ := hsel
        suffices H : y (sel j) = false by simpa only [hj] using H
        revert hj
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
          · intro _; exact hs.1 j
          · intro H
            obtain ⟨⟨j,l⟩,rfl⟩ := finProdFinEquiv.surjective j
            change sel (sample j l) = _ at H
            rw [hLow] at H
            have hh := congrArg Fin.val H
            have Hlt := (finProdFinEquiv ((j.castAdd k),(Fin.natAdd a l))).isLt
            change (low j l).val = N+i.val at hh
            change (low j l).val < N at Hlt
            omega
        · intro _; exact hs.2 j
      · exact hc _ hsel hD
  let highBits (j : Fin m) : Qubits a := fun i => y (high j i)
  let lowBits (j : Fin m) : Qubits b := fun i => y (low j i)
  let leftover (j : Fin k) : Qubits s := splitReg k s (y ∘ dorm) j
  have hAll :
      (fun j => splitReg (m+k) s (y ∘ Fin.castAdd extra) j) =
        Fin.append (fun j : Fin m => Fin.append (highBits j) (lowBits j)) leftover := by
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [Fin.append_left]
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]; rfl
      · rw [Fin.append_right]; rfl
    · rw [Fin.append_right]
      funext i
      change y ((finProdFinEquiv (Fin.natAdd m j,i)).castAdd extra) =
        y (dorm (finProdFinEquiv (j,i)))
      rw [hDread]
  have hFactor := (active_direction_amplitude_factor a b m k hn w hw).2.2 highBits lowBits leftover
  have zh : (∀ j, highBits j = (fun _ => false)) ↔ hZero :=
    ⟨fun H j i => congrFun (H j) i,fun H j => funext (H j)⟩
  have hProduct :
      (∏ j : Fin (m+k), dirAmp s w (splitReg (m+k) s (y ∘ Fin.castAdd extra) j)) =
        if hZero then (∏ j : Fin m, u (lowBits j))*(∏ j : Fin k, dirAmp s w (leftover j)) else 0 := by
    simp_rw [hAll]
    simpa only [zh] using hFactor
  change (if eZero then _ else 0) = if cZero then _ else 0
  rw [hProduct]
  have hloc : loc (y ∘ sel) = if sZero then ∏ j : Fin m, u (lowBits j) else 0 := by
    have reads (j : Fin m) : (fun i => (y ∘ sel) (sample j i)) = lowBits j :=
      funext (fun i => congrArg y (hLow j i))
    change (if sZero then ∏ j : Fin m, u (fun i => (y ∘ sel) (sample j i)) else 0) = _
    simp only [reads]
  rw [hloc]
  by_cases h : eZero ∧ hZero
  · have H := E.mp h
    simp [h.1,h.2,H.1,H.2,leftover]
  · have H : ¬(cZero ∧ sZero) := mt E.mpr h
    by_cases h1 : eZero <;> by_cases h2 : hZero <;>
      by_cases h3 : cZero <;> by_cases h4 : sZero <;>
      simp_all
