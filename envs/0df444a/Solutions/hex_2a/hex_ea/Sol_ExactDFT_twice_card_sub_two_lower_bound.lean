-- Prove2me | solution 1 for ExactDFT.twice_card_sub_two_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-01T02:25:22.109347+00:00
-- url     : https://prove2.me/submissions/b98e7eba-6c7c-47ed-8172-957845bc5605

import Mathlib
import Definitions.hex_30.hex_2a.Def_ExactDFT_CircuitModel

section -- DFTColor


namespace ExactDFT

variable {I K : Type} [Fintype I] [DecidableEq I] [Semiring K]

/-- Each gate merges at most two classes of input indices. Every wire can
depend only on the basis inputs assigned to its own class. -/
theorem wire_color_count {s : ℕ} (p : Program K I s) :
    ∃ color : I ⊕ Fin s → I,
      Fintype.card I ≤ (Finset.univ.image (fun i => color (.inl i))).card + s ∧
      ∀ i (w : I ⊕ Fin s), color (.inl i) ≠ color w →
        Sum.elim (Pi.single i (1 : K)) (p.value (Pi.single i 1)) w = 0 := by
  induction p with
  | nil =>
    refine ⟨Sum.elim id Fin.elim0,by simp,?_⟩
    intro i w h
    cases w with
    | inl k =>
      change i ≠ k at h
      simp [Pi.single_apply,Ne.symm h]
    | inr j => exact Fin.elim0 j
  | @step r p g ih =>
    obtain ⟨old,hcard,hs⟩ := ih
    let a := old g.left
    let b := old g.right
    let merge := fun k : I => if k=b then a else k
    let colors : I ⊕ Fin (r+1) → I :=
      Sum.elim (fun k => merge (old (.inl k))) (Fin.cases a (fun j => merge (old (.inr j))))
    let U := Finset.univ.image (fun i => old (.inl i))
    let V := Finset.univ.image (fun i => colors (.inl i))
    have incl : U.erase b ⊆ V := by
      intro z hz
      obtain ⟨hn,hu⟩ := Finset.mem_erase.mp hz
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hu
      refine Finset.mem_image.mpr ⟨i,Finset.mem_univ _,?_⟩
      change merge (old (.inl i)) = z
      rw [hi]
      simp [merge,hn]
    have hV : U.card ≤ V.card+1 := by
      have hErase := Finset.card_le_card incl
      by_cases hb : b ∈ U
      · exact (Nat.le_of_eq (Finset.card_erase_add_one hb).symm).trans
          (Nat.add_le_add_right hErase 1)
      · rw [Finset.erase_eq_of_notMem hb] at hErase
        omega
    change Fintype.card I ≤ U.card+r at hcard
    refine ⟨colors,by change Fintype.card I ≤ V.card+(r+1); omega,?_⟩
    intro i w h
    have retain (q : I ⊕ Fin r) (ne : merge (old (.inl i)) ≠ merge (old q)) :
        Sum.elim (Pi.single i (1 : K)) (p.value (Pi.single i 1)) q = 0 :=
      hs i q (fun eq => ne (congrArg merge eq))
    cases w with
    | inl k =>
      exact retain (.inl k) h
    | inr j =>
      refine Fin.cases ?_ (fun l => ?_) j h
      · intro hn
        have hl : merge (old g.left) = a := by
          change merge a = a
          by_cases he : a=b <;> simp [merge,he]
        have hr : merge (old g.right) = a := by change merge b = a; simp [merge]
        have hd : merge (old (.inl i)) ≠ a := hn
        have eql := retain g.left (fun eq => hd (eq.trans hl))
        have eqr := retain g.right (fun eq => hd (eq.trans hr))
        simpa only [Sum.elim_inr,Program.value,Fin.cases_zero,BinaryGate.eval,eql,eqr,mul_zero,add_zero]
      · intro hn
        have hz := retain (.inr l) (by simpa only [colors,Sum.elim_inl,Sum.elim_inr,Fin.cases_succ] using hn)
        simpa only [Sum.elim_inr,Program.value,Fin.cases_succ] using hz

theorem dense_gate_time {s : ℕ} (p : Program K I s) (j : Fin s)
    (h : ∀ i, p.value (Pi.single i (1 : K)) j ≠ 0) :
    Fintype.card I ≤ s-j.val+1 := by
  induction p with
  | nil => exact Fin.elim0 j
  | @step r p g ih =>
    refine Fin.cases ?_ (fun k => ?_) j h
    · intro hn
      obtain ⟨color,hcount,hs⟩ := wire_color_count (Program.step p g)
      have constant (i : I) : color (.inl i) = color (.inr 0) := by
        by_contra hne
        exact hn i (hs i (.inr 0) hne)
      have hOne : (Finset.univ.image (fun i => color (.inl i))).card ≤ 1 := by
        calc
          _ ≤ ({color (.inr 0)} : Finset I).card := by
            apply Finset.card_le_card
            intro a ha
            obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
            simp [constant i]
          _ = 1 := Finset.card_singleton _
      simp only [Fin.val_zero, Nat.sub_zero]
      omega
    · intro hn
      have bound := ih k (fun i => by simpa [Program.value] using hn i)
      simp only [Fin.val_succ]
      omega

#print axioms wire_color_count
#print axioms dense_gate_time

end ExactDFT

end

section -- DFTStrongLinear


namespace ExactDFT

/- The readout argument adapts ExactDFT.linear_lower_bound from the earlier
queelius proof on Prove2Me (048bea27-87ea-588d-bd59-110595361c93). -/
theorem twice_card_sub_two_le_dft_gates (n : ℕ) (hn : 2 ≤ n) (s : ℕ)
    (p : Circuit ℂ (Fin n) (Fin n) s) (hp : p.matrix = dftMatrix n) :
    2*n-2 ≤ s := by
  classical
  let zeroCol : Fin n := ⟨0, by omega⟩
  let oneCol : Fin n := ⟨1, by omega⟩
  have hζ : IsPrimitiveRoot (root n) n := Complex.isPrimitiveRoot_exp n (by omega)
  have hNonzero (j i : Fin n) : p.matrix j i ≠ 0 := by
    rw [hp]
    exact pow_ne_zero _ (hζ.ne_zero (by omega))
  have matrix_apply (j i : Fin n) : p.matrix j i = p.eval (Pi.single i 1) j := by
    simp only [Circuit.matrix]
    exact congrArg (fun x => p.eval x j) (by
      funext k
      by_cases h : k = i <;> simp [h])
  have differsFrom (i : Fin n) : ∃ k : Fin n, k ≠ i := by
    by_cases hi : i = zeroCol
    · refine ⟨oneCol, ?_⟩
      rw [hi]
      intro he
      exact Nat.one_ne_zero (congrArg Fin.val he)
    · exact ⟨zeroCol,Ne.symm hi⟩
  have hgate (j : Fin n) : ∃ c r, p.output j = .scaled c (.inr r) := by
    cases h : p.output j with
    | zero =>
      exfalso
      apply hNonzero j zeroCol
      simp [matrix_apply, Circuit.eval, h, Readout.eval]
    | scaled c w =>
      cases w with
      | inr r => exact ⟨c,r,rfl⟩
      | inl i =>
        obtain ⟨k, hk⟩ := differsFrom i
        exfalso
        apply hNonzero j k
        simp [matrix_apply, Circuit.eval, h, Readout.eval, Pi.single_apply, hk.symm]
  choose coeff wire hwire using hgate
  have hrow (j i : Fin n) :
      coeff j * p.program.value (Pi.single i 1) (wire j) =
        root n ^ (j.val * i.val) := by
    calc
      _ = p.matrix j i := by simp [matrix_apply, Circuit.eval, hwire j, Readout.eval]
      _ = _ := by rw [hp]; rfl
  have hinj : Function.Injective wire := by
    intro a b hab
    have ha := hrow a zeroCol
    have hb := hrow b zeroCol
    simp only [zeroCol, mul_zero, pow_zero] at ha hb
    rw [← hab] at hb
    have hv : p.program.value (Pi.single zeroCol 1) (wire a) ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at ha
      exact zero_ne_one ha
    have hc := mul_right_cancel₀ hv (ha.trans hb.symm)
    have ha' := hrow a oneCol
    have hb' := hrow b oneCol
    rw [hc, hab] at ha'
    have hpows : root n ^ a.val = root n ^ b.val := by
      simpa only [oneCol, mul_one] using ha'.symm.trans hb'
    exact Fin.ext (hζ.pow_inj a.isLt b.isLt hpows)
  have bound (j : Fin n) : (wire j).val < s+2-n := by
    have dense (i : Fin n) : p.program.value (Pi.single i 1) (wire j) ≠ 0 := by
      intro hzero
      have h := hrow j i
      rw [hzero,mul_zero] at h
      exact (pow_ne_zero _ (hζ.ne_zero (by omega))) h.symm
    have h := dense_gate_time p.program (wire j) dense
    simp only [Fintype.card_fin] at h
    have hj := (wire j).isLt
    omega
  let inject : Fin n → Fin (s+2-n) := fun j => ⟨(wire j).val,bound j⟩
  have inj : Function.Injective inject := by
    intro a b h
    apply hinj
    apply Fin.ext
    exact congrArg (fun v : Fin (s+2-n) => v.val) h
  have hcard := Fintype.card_le_of_injective inject inj
  simp only [Fintype.card_fin] at hcard
  omega

#print axioms twice_card_sub_two_le_dft_gates

end ExactDFT

end

namespace ExactDFT

theorem _root_.solution (n : ℕ) (hn : 2 ≤ n) (s : ℕ)
    (p : Circuit ℂ (Fin n) (Fin n) s) (hp : p.matrix = dftMatrix n) :
    2*n-2 ≤ s := twice_card_sub_two_le_dft_gates n hn s p hp

end ExactDFT
