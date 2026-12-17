-- Prove2me | solution 1 for AdvFaultPCP.lemma_3_14
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:39:33.636916+00:00
-- url     : https://prove2.me/submissions/a821bd2b-b53d-4383-beec-e09f7b97a389

import Definitions.hex_7c.hex_cc.Def_AdvFaultPCP_Codes
import Definitions.hex_d6.hex_37.Def_AdvFaultPCP_Circuits
import Definitions.hex_7a.hex_2a.Def_AdvFaultPCP_Gadgets

set_option autoImplicit false

open AdvFaultPCP

open Classical

namespace L314

variable {F : Type} [Field F]

lemma runF_one {N : Type*} (R : Circuit F N) (Fa : Fault F N) (Y : N → F) :
    R.runF Fa Y 1 = Circuit.mask (R.act 1)
      (Fa 0 (Circuit.mask (R.act 1) (R.layer 0 (Circuit.mask (R.act 0) Y)))) := rfl

/-- For a time-1 circuit, the faulty output agrees with the fault-free output off the support of
the fault. -/
lemma out_eq_of_not_fault {N : Type*} (R : Circuit F N) (hT : R.T = 1) (Fa : Fault F N)
    (Y : N → F) (j : N) (hj : (j, 1) ∉ R.faultSupp Fa) :
    R.runF Fa Y 1 j = R.runF Circuit.noFault Y 1 j := by
  rw [runF_one, runF_one]
  by_cases hj1 : j ∈ R.act 1
  · simp only [Circuit.mask, hj1, if_true, Circuit.noFault]
    by_contra hne
    apply hj
    refine ⟨le_rfl, by omega, hj1, Circuit.mask (R.act 1) (R.layer 0 (Circuit.mask (R.act 0) Y)),
      ?_, ?_⟩
    · intro i hi
      simp [Circuit.mask, hi]
    · simpa [Circuit.mask, hj1] using hne
  · simp [Circuit.mask, hj1]

/-- An avoiding fault of a time-1 circuit acts on fewer than `λ_run` dits. -/
lemma fault_card {N : Type*} [Fintype N] (R : Circuit F N) (hT : R.T = 1) (Fa : Fault F N)
    (lam : ℝ) (hav : Avoids (perStep (atLeast lam) R.T) (R.faultSupp Fa)) :
    ((Finset.univ.filter (fun j => (j, 1) ∈ R.faultSupp Fa)).card : ℝ) < lam := by
  by_contra h
  push Not at h
  apply hav ((Finset.univ.filter (fun j => (j, 1) ∈ R.faultSupp Fa)).image (fun j => (j, 1)))
  · exact ⟨1, le_rfl, hT.ge, _, h, rfl⟩
  · intro q hq
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and] at hq
    obtain ⟨j, hj, rfl⟩ := hq
    exact hj

lemma avoids_of_subset {ι : Type*} (lam : ℝ) (S : Set ι) (A : Finset ι) (hSA : S ⊆ ↑A)
    (hA : (A.card : ℝ) < lam) : Avoids (atLeast lam) S := by
  intro E hE hES
  have hEA : E ⊆ A := fun x hx => hSA (hES hx)
  have h1 : (E.card : ℝ) ≤ A.card := by exact_mod_cast Finset.card_le_card hEA
  have h2 : lam ≤ (E.card : ℝ) := hE
  linarith

lemma card_of_avoids {ι : Type*} [Fintype ι] (lam : ℝ) (S : Set ι)
    (h : Avoids (atLeast lam) S) : ((Finset.univ.filter (fun j => j ∈ S)).card : ℝ) < lam := by
  by_contra h'
  push Not at h'
  apply h (Finset.univ.filter (fun j => j ∈ S)) h'
  intro x hx
  simpa using hx

lemma card_union3 {ι : Type*} [DecidableEq ι] (A B C : Finset ι) :
    ((A ∪ B ∪ C).card : ℝ) ≤ A.card + B.card + C.card := by
  have h1 := Finset.card_union_le (A ∪ B) C
  have h2 := Finset.card_union_le A B
  have : (A ∪ B ∪ C).card ≤ A.card + B.card + C.card := by omega
  exact_mod_cast this

lemma card_union4 {ι : Type*} [DecidableEq ι] (A B C D : Finset ι) :
    ((A ∪ B ∪ C ∪ D).card : ℝ) ≤ A.card + B.card + C.card + D.card := by
  have h1 := Finset.card_union_le (A ∪ B ∪ C) D
  have h2 := Finset.card_union_le (A ∪ B) C
  have h3 := Finset.card_union_le A B
  have : (A ∪ B ∪ C ∪ D).card ≤ A.card + B.card + C.card + D.card := by omega
  exact_mod_cast this

lemma push_id {N : Type*} (y : N → F) : Circuit.push (fun i : N => i) y = y := by
  funext j
  unfold Circuit.push
  have h : ∃ i, (fun i : N => i) i = j := ⟨j, rfl⟩
  rw [dif_pos h]
  exact congrArg y h.choose_spec

/-- Bad sets of a sum code: an avoided set restricts to avoided sets on the two blocks. -/
lemma sum_inl_card {ι1 ι2 M1 M2 : Type*} [Fintype ι1] (D1 : DCode F ι1 M1)
    (D2 : DCode F ι2 M2) (lam : ℝ) (hD1 : D1.bad = atLeast lam) (S : Set (ι1 ⊕ ι2))
    (h : Avoids (D1.sum D2).bad S) :
    ((Finset.univ.filter (fun j => Sum.inl j ∈ S)).card : ℝ) < lam := by
  by_contra h'
  push Not at h'
  apply h ((Finset.univ.filter (fun j => Sum.inl j ∈ S)).map Function.Embedding.inl)
    (Or.inl ⟨_, by rw [hD1]; exact h', rfl⟩)
  intro x hx
  simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
    Finset.mem_univ, true_and] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  exact hj

lemma sum_inr_card {ι1 ι2 M1 M2 : Type*} [Fintype ι2] (D1 : DCode F ι1 M1)
    (D2 : DCode F ι2 M2) (lam : ℝ) (hD2 : D2.bad = atLeast lam) (S : Set (ι1 ⊕ ι2))
    (h : Avoids (D1.sum D2).bad S) :
    ((Finset.univ.filter (fun j => Sum.inr j ∈ S)).card : ℝ) < lam := by
  by_contra h'
  push Not at h'
  apply h ((Finset.univ.filter (fun j => Sum.inr j ∈ S)).map Function.Embedding.inr)
    (Or.inr ⟨_, by rw [hD2]; exact h', rfl⟩)
  intro x hx
  simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
    Finset.mem_univ, true_and] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  exact hj

lemma avoids_sum {ι1 ι2 M1 M2 : Type*} (D1 : DCode F ι1 M1) (D2 : DCode F ι2 M2)
    (S : Set (ι1 ⊕ ι2)) (h1 : Avoids D1.bad (Sum.inl ⁻¹' S)) (h2 : Avoids D2.bad (Sum.inr ⁻¹' S)) :
    Avoids (D1.sum D2).bad S := by
  rintro E (⟨E1, hE1, rfl⟩ | ⟨E2, hE2, rfl⟩) hsub
  · apply h1 E1 hE1
    intro j hj
    exact hsub (Finset.mem_coe.mpr (Finset.mem_map_of_mem Function.Embedding.inl hj))
  · apply h2 E2 hE2
    intro j hj
    exact hsub (Finset.mem_coe.mpr (Finset.mem_map_of_mem Function.Embedding.inr hj))

end L314

namespace L314

variable {F : Type} [Field F]

lemma part_init {n k : ℕ} (C : Submodule F (Fin n → F)) (Enc : (Fin k → F) ≃ₗ[F] C)
    (lamRun : ℝ) :
    ∃ R : Circuit F (Fin n), UsesGateSet R {Gate.init} ∧ R.T = 1 ∧
      IsFTGadget R (fun e : Empty => e.elim) (fun i => i) (perStep (atLeast lamRun) R.T)
        DCode.trivial (DCode.ofLinear Enc lamRun) {fun _ => 0} := by
  let R : Circuit F (Fin n) :=
    { T := 1, act := fun t => if t = 0 then ∅ else Finset.univ, layer := fun _ _ => 0 }
  have hR0 : R.act 0 = ∅ := rfl
  have hR1 : R.act 1 = Finset.univ := rfl
  have hout0 : ∀ Y : Fin n → F, R.runF Circuit.noFault Y 1 = 0 := by
    intro Y
    funext j
    rw [runF_one]
    simp [Circuit.mask, Circuit.noFault, R]
  refine ⟨R, ?_, rfl, ?_⟩
  · intro t ht
    have ht0 : t = 0 := by
      have : t < 1 := ht
      omega
    subst ht0
    refine ⟨n, fun j => { g := Gate.init, ins := fun i => Fin.elim0 i, outs := fun _ => j },
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro p
      exact Fin.elim0 p.2
    · rw [hR0]
      ext x
      simp only [Set.mem_range, Finset.coe_empty, Set.mem_empty_iff_false, iff_false]
      rintro ⟨p, _⟩
      exact Fin.elim0 p.2
    · rintro ⟨a, i⟩ ⟨b, i'⟩ h
      simp only at h
      subst h
      have hi : i = i' := Fin.ext (by have := i.isLt; have := i'.isLt; simp [Gate.init] at *; omega)
      subst hi
      rfl
    · rw [hR1]
      ext x
      simp only [Set.mem_range, Finset.coe_univ, Set.mem_univ, iff_true]
      exact ⟨⟨x, ⟨0, by simp [Gate.init]⟩⟩, rfl⟩
    · intro a l h1
      exact absurd h1 (by simp [Gate.init])
    · intro s _ a k'
      simp [R, Gate.init]
    · intro a
      left
      rfl
  · refine ⟨⟨fun e => e.elim, ?_, Function.injective_id, ?_⟩, ?_, ?_⟩
    · ext x
      simp only [Set.mem_range, IsEmpty.exists_iff, false_iff]
      rw [hR0]
      simp
    · rw [hR1]
      ext x
      simp
    · intro x
      refine ⟨fun _ => 0, rfl, ?_⟩
      funext i
      simp only [Circuit.outF, show R.T = 1 from rfl, hout0]
      simp [DCode.ofLinear]
    · intro x y _ Fa hav
      refine ⟨(DCode.ofLinear Enc lamRun).enc ((fun _ => 0) x), ⟨fun _ => 0, rfl, rfl⟩, ?_⟩
      apply avoids_of_subset lamRun _ (Finset.univ.filter (fun j => (j, 1) ∈ R.faultSupp Fa))
      · intro j hj
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
        by_contra hjf
        apply hj
        simp only [Circuit.outF, Pi.sub_apply, show R.T = 1 from rfl]
        rw [out_eq_of_not_fault R rfl Fa _ j hjf, hout0]
        simp [DCode.ofLinear]
      · exact fault_card R rfl Fa lamRun hav

lemma part_term {n k : ℕ} (C : Submodule F (Fin n → F)) (Enc : (Fin k → F) ≃ₗ[F] C)
    (lamIn : ℝ) :
    ∃ R : Circuit F (Fin n), UsesGateSet R {Gate.term} ∧ R.T = 1 ∧
      IsFTGadget R (fun i => i) (fun e : Empty => e.elim) ∅
        (DCode.ofLinear Enc lamIn) DCode.trivial {fun _ => ()} := by
  let R : Circuit F (Fin n) :=
    { T := 1, act := fun t => if t = 0 then Finset.univ else ∅, layer := fun _ _ => 0 }
  have hR0 : R.act 0 = Finset.univ := rfl
  have hR1 : R.act 1 = ∅ := rfl
  refine ⟨R, ?_, rfl, ?_⟩
  · intro t ht
    have ht0 : t = 0 := by
      have : t < 1 := ht
      omega
    subst ht0
    refine ⟨n, fun j => { g := Gate.term, ins := fun _ => j, outs := fun i => Fin.elim0 i },
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rintro ⟨a, i⟩ ⟨b, i'⟩ h
      simp only at h
      subst h
      have hi : i = i' := Fin.ext (by have := i.isLt; have := i'.isLt; simp [Gate.term] at *; omega)
      subst hi
      rfl
    · rw [hR0]
      ext x
      simp only [Set.mem_range, Finset.coe_univ, Set.mem_univ, iff_true]
      exact ⟨⟨x, ⟨0, by simp [Gate.term]⟩⟩, rfl⟩
    · intro p
      exact Fin.elim0 p.2
    · rw [hR1]
      ext x
      simp only [Set.mem_range, Finset.coe_empty, Set.mem_empty_iff_false, iff_false]
      rintro ⟨p, _⟩
      exact Fin.elim0 p.2
    · intro a l _ h2
      exact absurd h2 (by simp [Gate.term])
    · intro s _ a k'
      exact Fin.elim0 k'
    · intro a
      left
      rfl
  · refine ⟨⟨Function.injective_id, ?_, fun e => e.elim, ?_⟩, ?_, ?_⟩
    · rw [hR0]
      ext x
      simp
    · ext x
      simp only [Set.mem_range, IsEmpty.exists_iff, false_iff]
      rw [show R.T = 1 from rfl, hR1]
      simp
    · intro x
      refine ⟨fun _ => (), rfl, ?_⟩
      funext e
      exact e.elim
    · intro x y _ Fa _
      refine ⟨DCode.trivial.enc ((fun _ => ()) x), ⟨fun _ => (), rfl, rfl⟩, ?_⟩
      intro E hE
      exact absurd hE (by simp [DCode.trivial])

end L314

namespace L314

variable {F : Type} [Field F]

lemma avoids_sum_inl {ι1 ι2 M1 M2 : Type*} (D1 : DCode F ι1 M1) (D2 : DCode F ι2 M2)
    (S : Set (ι1 ⊕ ι2)) (h : Avoids (D1.sum D2).bad S) : Avoids D1.bad (Sum.inl ⁻¹' S) := by
  intro E hE hsub
  apply h (E.map Function.Embedding.inl) (Or.inl ⟨E, hE, rfl⟩)
  intro x hx
  simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  exact hsub hj

lemma avoids_sum_inr {ι1 ι2 M1 M2 : Type*} (D1 : DCode F ι1 M1) (D2 : DCode F ι2 M2)
    (S : Set (ι1 ⊕ ι2)) (h : Avoids (D1.sum D2).bad S) : Avoids D2.bad (Sum.inr ⁻¹' S) := by
  intro E hE hsub
  apply h (E.map Function.Embedding.inr) (Or.inr ⟨E, hE, rfl⟩)
  intro x hx
  simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  exact hsub hj

lemma card_inl_le {N1 N2 : Type*} [Fintype N1] [Fintype N2] (P : N1 ⊕ N2 → Prop) :
    ((Finset.univ.filter (fun j => P (Sum.inl j))).card : ℝ) ≤
      (Finset.univ.filter P).card := by
  have : (Finset.univ.filter (fun j => P (Sum.inl j))).card ≤ (Finset.univ.filter P).card := by
    apply Finset.card_le_card_of_injOn Sum.inl
    · intro j hj
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hj ⊢
      exact hj
    · exact Sum.inl_injective.injOn
  exact_mod_cast this

lemma card_inr_le {N1 N2 : Type*} [Fintype N1] [Fintype N2] (P : N1 ⊕ N2 → Prop) :
    ((Finset.univ.filter (fun j => P (Sum.inr j))).card : ℝ) ≤
      (Finset.univ.filter P).card := by
  have : (Finset.univ.filter (fun j => P (Sum.inr j))).card ≤ (Finset.univ.filter P).card := by
    apply Finset.card_le_card_of_injOn Sum.inr
    · intro j hj
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hj ⊢
      exact hj
    · exact Sum.inr_injective.injOn
  exact_mod_cast this

lemma part_X {n k : ℕ} (C : Submodule F (Fin n → F)) (Enc : (Fin k → F) ≃ₗ[F] C)
    (lamIn lamRun : ℝ) (a : Fin k → F) :
    ∃ R : Circuit F (Fin n), UsesGateSet R (Set.range Gate.X) ∧ R.T = 1 ∧
      IsFTGadget R (fun i => i) (fun i => i) (perStep (atLeast lamRun) R.T)
        (DCode.ofLinear Enc lamIn) (DCode.ofLinear Enc (lamIn + lamRun)) {fun x => x + a} := by
  let R : Circuit F (Fin n) :=
    { T := 1, act := fun _ => Finset.univ, layer := fun _ s j => s j + (Enc a : Fin n → F) j }
  have hout0 : ∀ Y : Fin n → F,
      R.runF Circuit.noFault Y 1 = fun j => Y j + (Enc a : Fin n → F) j := by
    intro Y
    funext j
    rw [runF_one]
    simp [Circuit.mask, Circuit.noFault, R]
  refine ⟨R, ?_, rfl, ?_⟩
  · intro t ht
    have ht0 : t = 0 := by
      have : t < 1 := ht
      omega
    subst ht0
    let apps : Fin n → GateApp F (Fin n) := fun j =>
      { g := Gate.X ((Enc a : Fin n → F) j), ins := fun _ => j, outs := fun _ => j }
    refine ⟨n, apps, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rintro ⟨a', i⟩ ⟨b, i'⟩ h
      simp only at h
      subst h
      have hi : i = i' := Fin.ext (by have := i.isLt; have := i'.isLt; simp [apps, Gate.X] at *; omega)
      subst hi
      rfl
    · change Set.range _ = ((Finset.univ : Finset (Fin n)) : Set (Fin n))
      ext x
      simp only [Set.mem_range, Finset.coe_univ, Set.mem_univ, iff_true]
      exact ⟨⟨x, ⟨0, by simp [apps, Gate.X]⟩⟩, rfl⟩
    · rintro ⟨a', i⟩ ⟨b, i'⟩ h
      simp only at h
      subst h
      have hi : i = i' := Fin.ext (by have := i.isLt; have := i'.isLt; simp [apps, Gate.X] at *; omega)
      subst hi
      rfl
    · change Set.range _ = ((Finset.univ : Finset (Fin n)) : Set (Fin n))
      ext x
      simp only [Set.mem_range, Finset.coe_univ, Set.mem_univ, iff_true]
      exact ⟨⟨x, ⟨0, by simp [apps, Gate.X]⟩⟩, rfl⟩
    · intro a' l h1 h2
      rfl
    · intro s _ a' k'
      simp [R, apps, Gate.X]
    · intro j
      left
      exact ⟨_, rfl⟩
  · refine ⟨⟨Function.injective_id, ?_, Function.injective_id, ?_⟩, ?_, ?_⟩
    · ext x
      simp [R]
    · ext x
      simp [R]
    · intro x
      refine ⟨fun x => x + a, rfl, ?_⟩
      funext i
      simp only [Circuit.outF, show R.T = 1 from rfl, hout0, push_id]
      simp [DCode.ofLinear, map_add]
    · intro x y hdev Fa hav
      obtain ⟨c, hc, hyc⟩ := hdev
      rw [Set.mem_singleton_iff] at hc
      subst hc
      refine ⟨(DCode.ofLinear Enc (lamIn + lamRun)).enc ((fun x => x + a) x), ⟨_, rfl, rfl⟩, ?_⟩
      apply avoids_of_subset _ _
        ((Finset.univ.filter (fun j => j ∈ supp (y - (DCode.ofLinear Enc lamIn).enc x))) ∪
          Finset.univ.filter (fun j => (j, 1) ∈ R.faultSupp Fa))
      · intro j hj
        simp only [Finset.coe_union, Finset.coe_filter, Finset.mem_univ, true_and,
          Set.mem_union, Set.mem_setOf_eq]
        by_contra hcon
        push Not at hcon
        obtain ⟨h1, h2⟩ := hcon
        apply hj
        simp only [supp, Set.mem_setOf_eq, Pi.sub_apply, not_not, sub_eq_zero] at h1 ⊢
        simp only [Circuit.outF, show R.T = 1 from rfl]
        rw [out_eq_of_not_fault R rfl Fa _ j h2, hout0, push_id]
        simp only [DCode.ofLinear] at h1 ⊢
        rw [h1, map_add]
        rfl
      · have h1 := card_of_avoids lamIn _ hyc
        have h2 := fault_card R rfl Fa lamRun hav
        have h3 := Finset.card_union_le
          (Finset.univ.filter (fun j => j ∈ supp (y - (DCode.ofLinear Enc lamIn).enc x)))
          (Finset.univ.filter (fun j => (j, 1) ∈ R.faultSupp Fa))
        have h3' : (((Finset.univ.filter
            (fun j => j ∈ supp (y - (DCode.ofLinear Enc lamIn).enc x))) ∪
            Finset.univ.filter (fun j => (j, 1) ∈ R.faultSupp Fa)).card : ℝ) ≤
            ((Finset.univ.filter
              (fun j => j ∈ supp (y - (DCode.ofLinear Enc lamIn).enc x))).card : ℝ) +
            ((Finset.univ.filter (fun j => (j, 1) ∈ R.faultSupp Fa)).card : ℝ) := by
          exact_mod_cast h3
        linarith

end L314

namespace L314

variable {F : Type} [Field F]

lemma part_CX {n k : ℕ} (C : Submodule F (Fin n → F)) (Enc : (Fin k → F) ≃ₗ[F] C)
    (lamIn lamRun : ℝ) (hin : 0 ≤ lamIn) (a : F) :
    ∃ R : Circuit F (Fin n ⊕ Fin n), UsesGateSet R {Gate.CX a} ∧ R.T = 1 ∧
      IsFTGadget R (fun i => i) (fun i => i) (perStep (atLeast lamRun) R.T)
        ((DCode.ofLinear Enc lamIn).sum (DCode.ofLinear Enc lamIn))
        ((DCode.ofLinear Enc (2 * lamIn + lamRun)).sum (DCode.ofLinear Enc (2 * lamIn + lamRun)))
        {fun x => (x.1, a • x.1 + x.2)} := by
  let lay : (Fin n ⊕ Fin n → F) → (Fin n ⊕ Fin n → F) := fun s =>
    Sum.elim (fun j => s (Sum.inl j)) (fun j => a * s (Sum.inl j) + s (Sum.inr j))
  let R : Circuit F (Fin n ⊕ Fin n) :=
    { T := 1, act := fun _ => Finset.univ, layer := fun _ => lay }
  have hout0 : ∀ Y, R.runF Circuit.noFault Y 1 = lay Y := by
    intro Y
    funext j
    rw [runF_one]
    cases j <;> simp [Circuit.mask, Circuit.noFault, R, lay]
  refine ⟨R, ?_, rfl, ?_⟩
  · intro t ht
    have ht0 : t = 0 := by
      have : t < 1 := ht
      omega
    subst ht0
    let sel : Fin n → ℕ → Fin n ⊕ Fin n := fun j l => if l = 0 then Sum.inl j else Sum.inr j
    let apps : Fin n → GateApp F (Fin n ⊕ Fin n) := fun j =>
      { g := Gate.CX a, ins := fun i => sel j i.val, outs := fun i => sel j i.val }
    have hinj : ∀ (j j' : Fin n) (i i' : ℕ), i < 2 → i' < 2 → sel j i = sel j' i' →
        j = j' ∧ i = i' := by
      intro j j' i i' hi hi' h
      interval_cases i <;> interval_cases i' <;> simp [sel] at h <;> simp [h]
    refine ⟨n, apps, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rintro ⟨j, ⟨i, hi⟩⟩ ⟨j', ⟨i', hi'⟩⟩ h
      have hi2 : i < 2 := by simpa [apps, Gate.CX] using hi
      have hi2' : i' < 2 := by simpa [apps, Gate.CX] using hi'
      obtain ⟨rfl, rfl⟩ := hinj j j' i i' hi2 hi2' h
      rfl
    · change Set.range _ = ((Finset.univ : Finset (Fin n ⊕ Fin n)) : Set (Fin n ⊕ Fin n))
      ext x
      simp only [Set.mem_range, Finset.coe_univ, Set.mem_univ, iff_true]
      cases x with
      | inl j => exact ⟨⟨j, ⟨0, by simp [apps, Gate.CX]⟩⟩, by simp [apps, sel]⟩
      | inr j => exact ⟨⟨j, ⟨1, by simp [apps, Gate.CX]⟩⟩, by simp [apps, sel]⟩
    · rintro ⟨j, ⟨i, hi⟩⟩ ⟨j', ⟨i', hi'⟩⟩ h
      have hi2 : i < 2 := by simpa [apps, Gate.CX] using hi
      have hi2' : i' < 2 := by simpa [apps, Gate.CX] using hi'
      obtain ⟨rfl, rfl⟩ := hinj j j' i i' hi2 hi2' h
      rfl
    · change Set.range _ = ((Finset.univ : Finset (Fin n ⊕ Fin n)) : Set (Fin n ⊕ Fin n))
      ext x
      simp only [Set.mem_range, Finset.coe_univ, Set.mem_univ, iff_true]
      cases x with
      | inl j => exact ⟨⟨j, ⟨0, by simp [apps, Gate.CX]⟩⟩, by simp [apps, sel]⟩
      | inr j => exact ⟨⟨j, ⟨1, by simp [apps, Gate.CX]⟩⟩, by simp [apps, sel]⟩
    · intro a' l h1 h2
      rfl
    · intro s _ j kk
      obtain ⟨kv, hk⟩ := kk
      have hk2 : kv < 2 := by simpa [apps, Gate.CX] using hk
      interval_cases kv <;> simp [R, lay, apps, sel, Gate.CX]
    · intro j
      left
      rfl
  · refine ⟨⟨Function.injective_id, ?_, Function.injective_id, ?_⟩, ?_, ?_⟩
    · ext x
      simp [R]
    · ext x
      simp [R]
    · intro x
      refine ⟨_, rfl, ?_⟩
      funext i
      simp only [Circuit.outF, show R.T = 1 from rfl, hout0, push_id]
      cases i with
      | inl j => simp [lay, DCode.sum, DCode.ofLinear]
      | inr j => simp [lay, DCode.sum, DCode.ofLinear, map_add, map_smul]
    · intro x y hdev Fa hav
      obtain ⟨c, hc, hyc⟩ := hdev
      rw [Set.mem_singleton_iff] at hc
      subst hc
      have hF := fault_card R rfl Fa lamRun hav
      have hA1 := sum_inl_card (DCode.ofLinear Enc lamIn) (DCode.ofLinear Enc lamIn) lamIn rfl _ hyc
      have hA2 := sum_inr_card (DCode.ofLinear Enc lamIn) (DCode.ofLinear Enc lamIn) lamIn rfl _ hyc
      have hF1 := card_inl_le (fun p => (p, 1) ∈ R.faultSupp Fa)
      have hF2 := card_inr_le (fun p => (p, 1) ∈ R.faultSupp Fa)
      refine ⟨_, ⟨_, rfl, rfl⟩, ?_⟩
      apply avoids_sum
      · apply avoids_of_subset _ _
          (Finset.univ.filter (fun j => Sum.inl j ∈
              supp (y - ((DCode.ofLinear Enc lamIn).sum (DCode.ofLinear Enc lamIn)).enc x)) ∪
            Finset.univ.filter (fun j => (Sum.inl j, 1) ∈ R.faultSupp Fa))
        · intro j hj
          simp only [Finset.coe_union, Finset.coe_filter, Finset.mem_univ, true_and,
            Set.mem_union, Set.mem_setOf_eq]
          by_contra hcon
          push Not at hcon
          obtain ⟨h1, h2⟩ := hcon
          apply hj
          simp only [supp, Set.mem_setOf_eq, Pi.sub_apply, not_not,
            sub_eq_zero] at h1 ⊢
          simp only [Circuit.outF, show R.T = 1 from rfl]
          rw [out_eq_of_not_fault R rfl Fa _ _ h2, hout0, push_id]
          simpa [lay, DCode.sum, DCode.ofLinear] using h1
        · have h3 := Finset.card_union_le
            (Finset.univ.filter (fun j => Sum.inl j ∈
              supp (y - ((DCode.ofLinear Enc lamIn).sum (DCode.ofLinear Enc lamIn)).enc x)))
            (Finset.univ.filter (fun j => (Sum.inl j, 1) ∈ R.faultSupp Fa))
          have h3' : ((Finset.univ.filter (fun j => Sum.inl j ∈
              supp (y - ((DCode.ofLinear Enc lamIn).sum (DCode.ofLinear Enc lamIn)).enc x)) ∪
              Finset.univ.filter (fun j => (Sum.inl j, 1) ∈ R.faultSupp Fa)).card : ℝ) ≤
              ((Finset.univ.filter (fun j => Sum.inl j ∈
                supp (y - ((DCode.ofLinear Enc lamIn).sum
                  (DCode.ofLinear Enc lamIn)).enc x))).card : ℝ) +
              ((Finset.univ.filter (fun j => (Sum.inl j, 1) ∈ R.faultSupp Fa)).card : ℝ) := by
            exact_mod_cast h3
          linarith
      · apply avoids_of_subset _ _
          (Finset.univ.filter (fun j => Sum.inl j ∈
              supp (y - ((DCode.ofLinear Enc lamIn).sum (DCode.ofLinear Enc lamIn)).enc x)) ∪
            Finset.univ.filter (fun j => Sum.inr j ∈
              supp (y - ((DCode.ofLinear Enc lamIn).sum (DCode.ofLinear Enc lamIn)).enc x)) ∪
            Finset.univ.filter (fun j => (Sum.inr j, 1) ∈ R.faultSupp Fa))
        · intro j hj
          simp only [Finset.coe_union, Finset.coe_filter, Finset.mem_univ, true_and,
            Set.mem_union, Set.mem_setOf_eq]
          by_contra hcon
          push Not at hcon
          obtain ⟨⟨h1, h1'⟩, h2⟩ := hcon
          apply hj
          simp only [supp, Set.mem_setOf_eq, Pi.sub_apply, not_not,
            sub_eq_zero] at h1 h1' ⊢
          simp only [Circuit.outF, show R.T = 1 from rfl]
          rw [out_eq_of_not_fault R rfl Fa _ _ h2, hout0, push_id]
          simp only [lay, DCode.sum, DCode.ofLinear, Sum.elim_inl, Sum.elim_inr] at h1 h1' ⊢
          rw [h1, h1', map_add, map_smul]
          rfl
        · have h3 := card_union3
            (Finset.univ.filter (fun j => Sum.inl j ∈
              supp (y - ((DCode.ofLinear Enc lamIn).sum (DCode.ofLinear Enc lamIn)).enc x)))
            (Finset.univ.filter (fun j => Sum.inr j ∈
              supp (y - ((DCode.ofLinear Enc lamIn).sum (DCode.ofLinear Enc lamIn)).enc x)))
            (Finset.univ.filter (fun j => (Sum.inr j, 1) ∈ R.faultSupp Fa))
          linarith

end L314

namespace L314

variable {F : Type} [Field F]

lemma part_CCX {n k : ℕ} (C : Submodule F (Fin n → F)) (Enc : (Fin k → F) ≃ₗ[F] C)
    (lamIn lamRun : ℝ) (hin : 0 ≤ lamIn)
    (κ' : Type) [Fintype κ'] (C' : Submodule F (Fin n → F)) (Enc' : (Fin k ⊕ κ' → F) ≃ₗ[F] C')
    (hprod : ∀ x1 x2 : Fin k → F, ∃ x' : κ' → F,
        (Enc x1 : Fin n → F) * (Enc x2 : Fin n → F) = (Enc' (Sum.elim (x1 * x2) x') : Fin n → F))
    (a : F) :
    ∃ R : Circuit F ((Fin n ⊕ Fin n) ⊕ Fin n), UsesGateSet R {Gate.CCX a} ∧ R.T = 1 ∧
        IsFTGadget R (fun i => i) (fun i => i) (perStep (atLeast lamRun) R.T)
          (((DCode.ofLinear Enc lamIn).sum (DCode.ofLinear Enc lamIn)).sum
            (DCode.ofLinear Enc' lamIn))
          (((DCode.ofLinear Enc (3 * lamIn + lamRun)).sum
              (DCode.ofLinear Enc (3 * lamIn + lamRun))).sum
            (DCode.ofLinear Enc' (3 * lamIn + lamRun)))
          {o | ∃ x' : κ' → F, o = fun x => ((x.1.1, x.1.2),
            x.2 + Sum.elim (a • (x.1.1 * x.1.2)) x')} := by
  let lay : ((Fin n ⊕ Fin n) ⊕ Fin n → F) → ((Fin n ⊕ Fin n) ⊕ Fin n → F) := fun s =>
    Sum.elim (Sum.elim (fun j => s (Sum.inl (Sum.inl j))) (fun j => s (Sum.inl (Sum.inr j))))
      (fun j => a * s (Sum.inl (Sum.inl j)) * s (Sum.inl (Sum.inr j)) + s (Sum.inr j))
  let R : Circuit F ((Fin n ⊕ Fin n) ⊕ Fin n) :=
    { T := 1, act := fun _ => Finset.univ, layer := fun _ => lay }
  have hout0 : ∀ Y, R.runF Circuit.noFault Y 1 = lay Y := by
    intro Y
    funext j
    rw [runF_one]
    rcases j with (j | j) | j <;> simp [Circuit.mask, Circuit.noFault, R, lay]
  -- the third block computes the Schur-product correction
  have key3 : ∀ (x : ((Fin k → F) × (Fin k → F)) × (Fin k ⊕ κ' → F)) (x' : κ' → F),
      (Enc x.1.1 : Fin n → F) * (Enc x.1.2 : Fin n → F) =
        (Enc' (Sum.elim (x.1.1 * x.1.2) x') : Fin n → F) → ∀ j,
      a * (Enc x.1.1 : Fin n → F) j * (Enc x.1.2 : Fin n → F) j + (Enc' x.2 : Fin n → F) j =
        (Enc' (x.2 + Sum.elim (a • (x.1.1 * x.1.2)) (a • x')) : Fin n → F) j := by
    intro x x' hx j
    have hsm : Sum.elim (a • (x.1.1 * x.1.2)) (a • x') = a • Sum.elim (x.1.1 * x.1.2) x' := by
      funext i
      cases i <;> rfl
    rw [hsm, map_add, map_smul]
    have hj := congrFun hx j
    simp only [Pi.mul_apply] at hj
    simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← hj]
    ring
  refine ⟨R, ?_, rfl, ?_⟩
  · intro t ht
    have ht0 : t = 0 := by
      have : t < 1 := ht
      omega
    subst ht0
    let sel : Fin n → ℕ → (Fin n ⊕ Fin n) ⊕ Fin n := fun j l =>
      if l = 0 then Sum.inl (Sum.inl j) else if l = 1 then Sum.inl (Sum.inr j) else Sum.inr j
    let apps : Fin n → GateApp F ((Fin n ⊕ Fin n) ⊕ Fin n) := fun j =>
      { g := Gate.CCX a, ins := fun i => sel j i.val, outs := fun i => sel j i.val }
    have hinj : ∀ (j j' : Fin n) (i i' : ℕ), i < 3 → i' < 3 → sel j i = sel j' i' →
        j = j' ∧ i = i' := by
      intro j j' i i' hi hi' h
      interval_cases i <;> interval_cases i' <;> simp [sel] at h <;> simp [h]
    have hrange : ∀ x : (Fin n ⊕ Fin n) ⊕ Fin n, ∃ j : Fin n, ∃ l : ℕ, l < 3 ∧ sel j l = x := by
      intro x
      rcases x with (j | j) | j
      · exact ⟨j, 0, by norm_num, by simp [sel]⟩
      · exact ⟨j, 1, by norm_num, by simp [sel]⟩
      · exact ⟨j, 2, by norm_num, by simp [sel]⟩
    refine ⟨n, apps, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rintro ⟨j, ⟨i, hi⟩⟩ ⟨j', ⟨i', hi'⟩⟩ h
      have hi2 : i < 3 := by simpa [apps, Gate.CCX] using hi
      have hi2' : i' < 3 := by simpa [apps, Gate.CCX] using hi'
      obtain ⟨rfl, rfl⟩ := hinj j j' i i' hi2 hi2' h
      rfl
    · change Set.range _ = ((Finset.univ : Finset ((Fin n ⊕ Fin n) ⊕ Fin n)) :
        Set ((Fin n ⊕ Fin n) ⊕ Fin n))
      ext x
      simp only [Set.mem_range, Finset.coe_univ, Set.mem_univ, iff_true]
      obtain ⟨j, l, hl, hx⟩ := hrange x
      exact ⟨⟨j, ⟨l, by simpa [apps, Gate.CCX] using hl⟩⟩, hx⟩
    · rintro ⟨j, ⟨i, hi⟩⟩ ⟨j', ⟨i', hi'⟩⟩ h
      have hi2 : i < 3 := by simpa [apps, Gate.CCX] using hi
      have hi2' : i' < 3 := by simpa [apps, Gate.CCX] using hi'
      obtain ⟨rfl, rfl⟩ := hinj j j' i i' hi2 hi2' h
      rfl
    · change Set.range _ = ((Finset.univ : Finset ((Fin n ⊕ Fin n) ⊕ Fin n)) :
        Set ((Fin n ⊕ Fin n) ⊕ Fin n))
      ext x
      simp only [Set.mem_range, Finset.coe_univ, Set.mem_univ, iff_true]
      obtain ⟨j, l, hl, hx⟩ := hrange x
      exact ⟨⟨j, ⟨l, by simpa [apps, Gate.CCX] using hl⟩⟩, hx⟩
    · intro a' l h1 h2
      rfl
    · intro s _ j kk
      obtain ⟨kv, hk⟩ := kk
      have hk2 : kv < 3 := by simpa [apps, Gate.CCX] using hk
      interval_cases kv <;> simp [R, lay, apps, sel, Gate.CCX]
    · intro j
      left
      rfl
  · refine ⟨⟨Function.injective_id, ?_, Function.injective_id, ?_⟩, ?_, ?_⟩
    · ext x
      simp [R]
    · ext x
      simp [R]
    · intro x
      obtain ⟨x', hx'⟩ := hprod x.1.1 x.1.2
      refine ⟨_, ⟨a • x', rfl⟩, ?_⟩
      funext i
      simp only [Circuit.outF, show R.T = 1 from rfl, hout0, push_id]
      rcases i with (j | j) | j
      · simp [lay, DCode.sum, DCode.ofLinear]
      · simp [lay, DCode.sum, DCode.ofLinear]
      · simp only [lay, DCode.sum, DCode.ofLinear, Sum.elim_inl, Sum.elim_inr]
        exact key3 x x' hx' j
    · intro x y hdev Fa hav
      obtain ⟨c, hc, hyc⟩ := hdev
      rw [Set.mem_singleton_iff] at hc
      subst hc
      obtain ⟨x', hx'⟩ := hprod x.1.1 x.1.2
      set S := supp (y - (((DCode.ofLinear Enc lamIn).sum (DCode.ofLinear Enc lamIn)).sum
        (DCode.ofLinear Enc' lamIn)).enc x) with hS
      have hF := fault_card R rfl Fa lamRun hav
      have hinner := avoids_sum_inl ((DCode.ofLinear Enc lamIn).sum (DCode.ofLinear Enc lamIn))
        (DCode.ofLinear Enc' lamIn) S hyc
      have hA1 := sum_inl_card (DCode.ofLinear Enc lamIn) (DCode.ofLinear Enc lamIn) lamIn rfl
        _ hinner
      have hA2 := sum_inr_card (DCode.ofLinear Enc lamIn) (DCode.ofLinear Enc lamIn) lamIn rfl
        _ hinner
      have hA3 := sum_inr_card ((DCode.ofLinear Enc lamIn).sum (DCode.ofLinear Enc lamIn))
        (DCode.ofLinear Enc' lamIn) lamIn rfl S hyc
      have hFl := card_inl_le (fun p => (p, 1) ∈ R.faultSupp Fa)
      have hFr := card_inr_le (fun p => (p, 1) ∈ R.faultSupp Fa)
      have hFll := card_inl_le (fun q => (Sum.inl q, 1) ∈ R.faultSupp Fa)
      have hFlr := card_inr_le (fun q => (Sum.inl q, 1) ∈ R.faultSupp Fa)
      refine ⟨_, ⟨_, ⟨a • x', rfl⟩, rfl⟩, ?_⟩
      apply avoids_sum
      · apply avoids_sum
        · apply avoids_of_subset _ _
            (Finset.univ.filter (fun j => Sum.inl j ∈ Sum.inl ⁻¹' S) ∪
              Finset.univ.filter (fun j => (Sum.inl (Sum.inl j), 1) ∈ R.faultSupp Fa))
          · intro j hj
            simp only [Finset.coe_union, Finset.coe_filter, Finset.mem_univ, true_and,
              Set.mem_union, Set.mem_setOf_eq]
            by_contra hcon
            push Not at hcon
            obtain ⟨h1, h2⟩ := hcon
            apply hj
            simp only [Set.mem_preimage, hS, supp, Set.mem_setOf_eq, Pi.sub_apply, not_not,
              sub_eq_zero] at h1 ⊢
            simp only [Circuit.outF, show R.T = 1 from rfl]
            rw [out_eq_of_not_fault R rfl Fa _ _ h2, hout0, push_id]
            simpa [lay, DCode.sum, DCode.ofLinear] using h1
          · have h3 := Finset.card_union_le
              (Finset.univ.filter (fun j => Sum.inl j ∈ Sum.inl ⁻¹' S))
              (Finset.univ.filter (fun j => (Sum.inl (Sum.inl j), 1) ∈ R.faultSupp Fa))
            have h3' : ((Finset.univ.filter (fun j => Sum.inl j ∈ Sum.inl ⁻¹' S) ∪
                Finset.univ.filter (fun j => (Sum.inl (Sum.inl j), 1) ∈ R.faultSupp Fa)).card
                  : ℝ) ≤
                ((Finset.univ.filter (fun j => Sum.inl j ∈ Sum.inl ⁻¹' S)).card : ℝ) +
                ((Finset.univ.filter
                  (fun j => (Sum.inl (Sum.inl j), 1) ∈ R.faultSupp Fa)).card : ℝ) := by
              exact_mod_cast h3
            linarith
        · apply avoids_of_subset _ _
            (Finset.univ.filter (fun j => Sum.inr j ∈ Sum.inl ⁻¹' S) ∪
              Finset.univ.filter (fun j => (Sum.inl (Sum.inr j), 1) ∈ R.faultSupp Fa))
          · intro j hj
            simp only [Finset.coe_union, Finset.coe_filter, Finset.mem_univ, true_and,
              Set.mem_union, Set.mem_setOf_eq]
            by_contra hcon
            push Not at hcon
            obtain ⟨h1, h2⟩ := hcon
            apply hj
            simp only [Set.mem_preimage, hS, supp, Set.mem_setOf_eq, Pi.sub_apply, not_not,
              sub_eq_zero] at h1 ⊢
            simp only [Circuit.outF, show R.T = 1 from rfl]
            rw [out_eq_of_not_fault R rfl Fa _ _ h2, hout0, push_id]
            simpa [lay, DCode.sum, DCode.ofLinear] using h1
          · have h3 := Finset.card_union_le
              (Finset.univ.filter (fun j => Sum.inr j ∈ Sum.inl ⁻¹' S))
              (Finset.univ.filter (fun j => (Sum.inl (Sum.inr j), 1) ∈ R.faultSupp Fa))
            have h3' : ((Finset.univ.filter (fun j => Sum.inr j ∈ Sum.inl ⁻¹' S) ∪
                Finset.univ.filter (fun j => (Sum.inl (Sum.inr j), 1) ∈ R.faultSupp Fa)).card
                  : ℝ) ≤
                ((Finset.univ.filter (fun j => Sum.inr j ∈ Sum.inl ⁻¹' S)).card : ℝ) +
                ((Finset.univ.filter
                  (fun j => (Sum.inl (Sum.inr j), 1) ∈ R.faultSupp Fa)).card : ℝ) := by
              exact_mod_cast h3
            linarith
      · apply avoids_of_subset _ _
          (Finset.univ.filter (fun j => Sum.inl j ∈ Sum.inl ⁻¹' S) ∪
            Finset.univ.filter (fun j => Sum.inr j ∈ Sum.inl ⁻¹' S) ∪
            Finset.univ.filter (fun j => Sum.inr j ∈ S) ∪
            Finset.univ.filter (fun j => (Sum.inr j, 1) ∈ R.faultSupp Fa))
        · intro j hj
          simp only [Finset.coe_union, Finset.coe_filter, Finset.mem_univ, true_and,
            Set.mem_union, Set.mem_setOf_eq]
          by_contra hcon
          push Not at hcon
          obtain ⟨⟨⟨h1, h1'⟩, h1''⟩, h2⟩ := hcon
          apply hj
          simp only [Set.mem_preimage, hS, supp, Set.mem_setOf_eq, Pi.sub_apply, not_not,
            sub_eq_zero] at h1 h1' h1'' ⊢
          simp only [Circuit.outF, show R.T = 1 from rfl]
          rw [out_eq_of_not_fault R rfl Fa _ _ h2, hout0, push_id]
          simp only [lay, DCode.sum, DCode.ofLinear, Sum.elim_inl, Sum.elim_inr] at h1 h1' h1'' ⊢
          rw [h1, h1', h1'']
          exact key3 x x' hx' j
        · have h3 := card_union4
            (Finset.univ.filter (fun j => Sum.inl j ∈ Sum.inl ⁻¹' S))
            (Finset.univ.filter (fun j => Sum.inr j ∈ Sum.inl ⁻¹' S))
            (Finset.univ.filter (fun j => Sum.inr j ∈ S))
            (Finset.univ.filter (fun j => (Sum.inr j, 1) ∈ R.faultSupp Fa))
          linarith

end L314

open L314 in
theorem solution {F : Type} [Field F] [Fintype F] (n k : ℕ) (C : Submodule F (Fin n → F))
    (Enc : (Fin k → F) ≃ₗ[F] C) (lamIn lamRun : ℝ) (hin : 0 ≤ lamIn) (hrun : 0 ≤ lamRun) :
    (∃ R : Circuit F (Fin n), UsesGateSet R {Gate.init} ∧ R.T = 1 ∧
      IsFTGadget R (fun e : Empty => e.elim) (fun i => i) (perStep (atLeast lamRun) R.T)
        DCode.trivial (DCode.ofLinear Enc lamRun) {fun _ => 0}) ∧
    (∃ R : Circuit F (Fin n), UsesGateSet R {Gate.term} ∧ R.T = 1 ∧
      IsFTGadget R (fun i => i) (fun e : Empty => e.elim) ∅
        (DCode.ofLinear Enc lamIn) DCode.trivial {fun _ => ()}) ∧
    (∀ a : Fin k → F, ∃ R : Circuit F (Fin n), UsesGateSet R (Set.range Gate.X) ∧ R.T = 1 ∧
      IsFTGadget R (fun i => i) (fun i => i) (perStep (atLeast lamRun) R.T)
        (DCode.ofLinear Enc lamIn) (DCode.ofLinear Enc (lamIn + lamRun)) {fun x => x + a}) ∧
    (∀ a : F, ∃ R : Circuit F (Fin n ⊕ Fin n), UsesGateSet R {Gate.CX a} ∧ R.T = 1 ∧
      IsFTGadget R (fun i => i) (fun i => i) (perStep (atLeast lamRun) R.T)
        ((DCode.ofLinear Enc lamIn).sum (DCode.ofLinear Enc lamIn))
        ((DCode.ofLinear Enc (2 * lamIn + lamRun)).sum (DCode.ofLinear Enc (2 * lamIn + lamRun)))
        {fun x => (x.1, a • x.1 + x.2)}) ∧
    (∀ (κ' : Type) [Fintype κ'] (C' : Submodule F (Fin n → F)) (Enc' : (Fin k ⊕ κ' → F) ≃ₗ[F] C'),
      schurSpan C C ≤ C' →
      (∀ x1 x2 : Fin k → F, ∃ x' : κ' → F,
        (Enc x1 : Fin n → F) * (Enc x2 : Fin n → F) = (Enc' (Sum.elim (x1 * x2) x') : Fin n → F)) →
      ∀ a : F, ∃ R : Circuit F ((Fin n ⊕ Fin n) ⊕ Fin n), UsesGateSet R {Gate.CCX a} ∧ R.T = 1 ∧
        IsFTGadget R (fun i => i) (fun i => i) (perStep (atLeast lamRun) R.T)
          (((DCode.ofLinear Enc lamIn).sum (DCode.ofLinear Enc lamIn)).sum
            (DCode.ofLinear Enc' lamIn))
          (((DCode.ofLinear Enc (3 * lamIn + lamRun)).sum
              (DCode.ofLinear Enc (3 * lamIn + lamRun))).sum
            (DCode.ofLinear Enc' (3 * lamIn + lamRun)))
          {o | ∃ x' : κ' → F, o = fun x => ((x.1.1, x.1.2),
            x.2 + Sum.elim (a • (x.1.1 * x.1.2)) x')}) :=
  ⟨part_init C Enc lamRun, part_term C Enc lamIn, fun a => part_X C Enc lamIn lamRun a,
    fun a => part_CX C Enc lamIn lamRun hin a,
    fun κ' _ C' Enc' _ hprod a => part_CCX C Enc lamIn lamRun hin κ' C' Enc' hprod a⟩
