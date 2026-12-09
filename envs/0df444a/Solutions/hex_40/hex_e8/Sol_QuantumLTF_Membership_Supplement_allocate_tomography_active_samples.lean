-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.allocate_tomography_active_samples
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T00:50:52.462106+00:00
-- url     : https://prove2.me/submissions/faf4994e-ce31-469c-9b1e-da89a792c8f1

import Mathlib
import Definitions.hex_47.hex_25.Def_QuantumLTF_Membership_splitReg
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography

set_option autoImplicit false
set_option linter.all false

open QAlgorithms QuantumLTF.Membership

theorem solution (K m s b high seed a p o : ℕ) (hm : m ≤ K) (hs : s = high+b) :
    let extra := seed+a+p+o
    ∃ (samples : Fin (m*b) ↪ Fin (K*s+extra))
      (selection : Fin (seed+m*b+a) ↪ Fin (K*s+extra))
      (post : Fin (seed+m*b+p) ↪ Fin (K*s+extra))
      (orient : Fin o ↪ Fin (K*s+extra)),
      (∀ j : Fin m, ∀ i : Fin b,
        samples (finProdFinEquiv (j,i)) =
          (finProdFinEquiv (Fin.castLE hm j, (Fin.natAdd high i).cast hs.symm)).castAdd extra) ∧
      (∀ i : Fin seed, selection ((i.castAdd (m*b)).castAdd a) =
        post ((i.castAdd (m*b)).castAdd p)) ∧
      (∀ i : Fin (m*b), selection ((Fin.natAdd seed i).castAdd a) = samples i ∧
        post ((Fin.natAdd seed i).castAdd p) = samples i) ∧
      (∀ i : Fin a, selection (Fin.natAdd (seed+m*b) i) ∉ Set.range post) ∧
      (∀ i, orient i ∉ Set.range selection ∧ orient i ∉ Set.range post) ∧
      (∀ i : Fin seed, K*s ≤ (selection ((i.castAdd (m*b)).castAdd a)).val) ∧
      (∀ i : Fin a, K*s ≤ (selection (Fin.natAdd (seed+m*b) i)).val) ∧
      (∀ i : Fin p, K*s ≤ (post (Fin.natAdd (seed+m*b) i)).val) ∧
      ∀ i, K*s ≤ (orient i).val := by
  intro extra
  let N := K*s
  let x : Fin (m*b) ↪ Fin N := {
    toFun := fun k =>
      let ji := finProdFinEquiv.symm k
      finProdFinEquiv (Fin.castLE hm ji.1,(Fin.natAdd high ji.2).cast hs.symm)
    inj' := by
      intro i j h
      apply finProdFinEquiv.symm.injective
      have H := finProdFinEquiv.injective h
      apply Prod.ext
      · exact Fin.castLE_injective hm (congrArg Prod.fst H)
      · apply Fin.ext
        have g := congrArg (fun z => z.2.val) H
        change high+(finProdFinEquiv.symm i).2.val = high+(finProdFinEquiv.symm j).2.val at g
        omega }
  let samples := x.trans (Fin.castAddEmb extra)
  let seedReg (i : Fin seed) : Fin (N+extra) := ⟨N+i,by dsimp [extra]; omega⟩
  let aReg (i : Fin a) : Fin (N+extra) := ⟨N+seed+i,by dsimp [extra]; omega⟩
  let pReg (i : Fin p) : Fin (N+extra) := ⟨N+seed+a+i,by dsimp [extra]; omega⟩
  let oReg (i : Fin o) : Fin (N+extra) := ⟨N+seed+a+p+i,by dsimp [extra]; omega⟩
  let core : Fin (seed+m*b) → Fin (N+extra) := Fin.addCases seedReg samples
  let S : Fin (seed+m*b+a) → Fin (N+extra) := Fin.addCases core aReg
  let P : Fin (seed+m*b+p) → Fin (N+extra) := Fin.addCases core pReg
  have Hcore (i : Fin (seed+m*b)) : (core i).val < N+seed := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [core,seedReg]
    · have h := (x j).isLt
      simpa [core, samples] using (h.trans_le (Nat.le_add_right ..))
  have C : Function.Injective core := by
    intro i j h
    revert h
    refine Fin.addCases (fun u => ?_) (fun u => ?_) i <;>
      refine Fin.addCases (fun v => ?_) (fun v => ?_) j <;> intro H
    · simp [core] at H
      have G := congrArg Fin.val H
      have G' : u = v := Fin.ext (by dsimp [seedReg] at G; omega)
      rw [G']
    · simp only [core,Fin.addCases_left,Fin.addCases_right] at H
      have G := congrArg Fin.val H
      change N+u.val = (x v).val at G
      exact False.elim (Nat.not_lt_of_ge (by omega) (x v).isLt)
    · simp only [core,Fin.addCases_left,Fin.addCases_right] at H
      have G := congrArg Fin.val H
      change (x u).val = N+v.val at G
      exact False.elim (Nat.not_lt_of_ge (by omega) (x u).isLt)
    · simp only [core,Fin.addCases_right] at H
      rw [samples.injective H]
  have extend {c : ℕ} (reg : Fin c → Fin (N+extra)) (offset : ℕ)
      (hread : ∀ i, (reg i).val = N+seed+offset+i.val) :
      Function.Injective (Fin.addCases core reg) := by
    intro i j h
    revert h
    refine Fin.addCases (fun u => ?_) (fun u => ?_) i <;>
      refine Fin.addCases (fun v => ?_) (fun v => ?_) j <;> intro H
    · simp only [Fin.addCases_left] at H
      rw [C H]
    · simp only [Fin.addCases_left,Fin.addCases_right] at H
      have G := congrArg Fin.val H
      rw [hread] at G
      have := Hcore u
      omega
    · simp only [Fin.addCases_left,Fin.addCases_right] at H
      have G := congrArg Fin.val H
      rw [hread] at G
      have := Hcore v
      omega
    · simp only [Fin.addCases_right] at H
      have G := congrArg Fin.val H
      rw [hread,hread] at G
      rw [show u=v by apply Fin.ext; omega]
  let selection : Fin (seed+m*b+a) ↪ Fin (N+extra) := ⟨S,extend aReg 0 (by intro i; rfl)⟩
  let post : Fin (seed+m*b+p) ↪ Fin (N+extra) := ⟨P,extend pReg a (by intro i; rfl)⟩
  let orient : Fin o ↪ Fin (N+extra) := ⟨oReg,by intro i j H; apply Fin.ext; have G := congrArg Fin.val H; dsimp [oReg] at G; omega⟩
  refine ⟨samples,selection,post,orient,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j i
    change (finProdFinEquiv _).castAdd extra = _
    simp [x]
  · intro i
    change S _ = P _
    simp [S,P]
  · intro i
    change S _ = samples i ∧ P _ = samples i
    simp [S,P,core]
  · rintro i ⟨j,h⟩
    have H := congrArg Fin.val h
    change (P j).val = (S (Fin.natAdd (seed+m*b) i)).val at H
    have HS : (S (Fin.natAdd (seed+m*b) i)).val = N+seed+i.val := by simp [S,aReg]
    rw [HS] at H
    revert H
    refine Fin.addCases (fun u => ?_) (fun u => ?_) j <;> intro G
    · simp only [P,Fin.addCases_left] at G
      have := Hcore u
      omega
    · simp only [P,Fin.addCases_right,pReg] at G
      omega
  · intro i
    constructor <;> rintro ⟨j,h⟩ <;>
      have H := congrArg Fin.val h
    · change (S j).val = N+seed+a+p+i.val at H
      revert H
      refine Fin.addCases (fun u => ?_) (fun u => ?_) j <;> intro G
      · simp only [S,Fin.addCases_left] at G
        have := Hcore u
        omega
      · simp only [S,Fin.addCases_right,aReg] at G
        omega
    · change (P j).val = N+seed+a+p+i.val at H
      revert H
      refine Fin.addCases (fun u => ?_) (fun u => ?_) j <;> intro G
      · simp only [P,Fin.addCases_left] at G
        have := Hcore u
        omega
      · simp only [P,Fin.addCases_right,pReg] at G
        omega
  · intro i
    change N ≤ (S _).val
    simp [S,core,seedReg]
  · intro i
    change N ≤ (S _).val
    simp [S,aReg]
    omega
  · intro i
    change N ≤ (P _).val
    simp [P,pReg]
    omega
  · intro i
    change N ≤ (oReg i).val
    simp [oReg]
    omega
