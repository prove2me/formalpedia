-- Prove2me | solution 1 for ContractionLemma.lemma_A_5_properties_of_Phi
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:37:13.624776+00:00
-- url     : https://prove2.me/submissions/5c47bccd-3676-403b-97a1-4d470a35ed5b

import Mathlib
import Definitions.hex_d3.hex_00.Def_ContractionLemma_Net
import Definitions.hex_75.hex_c0.Def_ContractionLemma_BipNet
import Definitions.hex_3b.hex_81.Def_ContractionLemma_BipNet_Phi

set_option autoImplicit false

open ContractionLemma

namespace P2M_001c1d8a

open MvPolynomial

lemma aeval_chi {σ R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (g : σ → S) (b : Bool)
    (p : MvPolynomial σ R) :
    MvPolynomial.aeval g (chi b p) = chi b (MvPolynomial.aeval g p) := by
  cases b <;> simp [chi]

lemma totalDegree_X_le' {σ R : Type*} [CommSemiring R] (s : σ) :
    (X s : MvPolynomial σ R).totalDegree ≤ 1 := by
  rw [X]
  refine (totalDegree_monomial_le _ _).trans ?_
  simp

lemma totalDegree_chi_le {σ R : Type*} [CommRing R] (b : Bool) (p : MvPolynomial σ R)
    (hp : p.totalDegree ≤ 1) : (chi b p).totalDegree ≤ 1 := by
  cases b
  · simp only [chi, Bool.false_eq_true, if_false]
    refine (totalDegree_sub _ _).trans ?_
    simp [hp]
  · simpa [chi] using hp

variable {U W E R : Type*} [Fintype U] [Fintype W] [Fintype E] [DecidableEq E] [CommRing R]

lemma deg_bound (G : BipNet U W E R) : G.Phi.totalDegree ≤ Fintype.card E := by
  unfold BipNet.Phi
  refine totalDegree_finsetSum_le fun Y _ => ?_
  refine totalDegree_finsetSum_le fun X _ => ?_
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ e, (chi (Y e) (∑ f, if X f then (MvPolynomial.X (e, f) : MvPolynomial (E × E) R)
          else 0)).totalDegree
      ≤ ∑ _e : E, 1 := by
        refine Finset.sum_le_sum fun e _ => totalDegree_chi_le _ _ ?_
        refine totalDegree_finsetSum_le fun f _ => ?_
        split_ifs
        · exact totalDegree_X_le' _
        · simp
    _ = Fintype.card E := by simp

lemma phiAt_eq {S : Type*} [CommRing S] [Algebra R S] (G : BipNet U W E R) (Wm : Matrix E E S) :
    G.PhiAt Wm = ∑ Y : E → Bool, ∑ X : E → Bool, algebraMap R S (G.rowProd Y * G.colProd X) *
      ∏ e, chi (Y e) (∑ f, if X f then Wm e f else 0) := by
  unfold BipNet.PhiAt BipNet.Phi
  rw [map_sum]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [map_mul, aeval_C, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [aeval_chi, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun f _ => ?_
  split_ifs <;> simp

lemma phiAt_one (G : BipNet U W E R) : G.PhiAt (1 : Matrix E E R) = G.Z := by
  rw [phiAt_eq]
  have key : ∀ Y X : E → Bool,
      (∏ e, chi (Y e) (∑ f, if X f then (1 : Matrix E E R) e f else 0)) =
        if Y = X then 1 else 0 := by
    intro Y X
    have h1 : ∀ e, (∑ f, if X f then (1 : Matrix E E R) e f else 0) = if X e then 1 else 0 := by
      intro e
      rw [Finset.sum_eq_single e]
      · simp [Matrix.one_apply_eq]
      · intro f _ hf
        simp [Matrix.one_apply_ne (Ne.symm hf)]
      · simp
    have h2 : ∀ e, chi (Y e) (∑ f, if X f then (1 : Matrix E E R) e f else 0) =
        if Y e = X e then 1 else 0 := by
      intro e
      rw [h1]
      cases Y e <;> cases X e <;> simp [chi]
    simp_rw [h2]
    rw [Fintype.prod_boole]
    congr 1
    apply propext
    simp [funext_iff]
  simp_rw [key, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Algebra.algebraMap_self_apply]
  unfold BipNet.Z Net.Z
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.prod_sum_type]
  rfl

section blocks

variable {Γ S : Type*} [Fintype Γ] [DecidableEq Γ] [CommRing S] [Algebra R S]

/-- the summand of `PhiGroup` -/
noncomputable def termG (G : BipNet U W E R) (rowGrp : U → Γ) (colGrp : W → Γ)
    (Wm : Matrix E E S) (g : Γ)
    (Y : {e : E // rowGrp (G.rowOf e) = g} → Bool) (X : {f : E // colGrp (G.colOf f) = g} → Bool) :
    S :=
  algebraMap R S
      ((∏ u : {u : U // rowGrp u = g},
          G.rowTable u.1 (fun e => Y ⟨e.1, (congrArg rowGrp e.2).trans u.2⟩)) *
        ∏ w : {w : W // colGrp w = g},
          G.colTable w.1 (fun f => X ⟨f.1, (congrArg colGrp f.2).trans w.2⟩)) *
    ∏ e : {e : E // rowGrp (G.rowOf e) = g},
      chi (Y e) (∑ f : {f : E // colGrp (G.colOf f) = g}, if X f then Wm e.1 f.1 else 0)

lemma phiGroup_eq (G : BipNet U W E R) (rowGrp : U → Γ) (colGrp : W → Γ) (g : Γ)
    (Wm : Matrix E E S) :
    G.PhiGroup rowGrp colGrp g Wm = ∑ Y, ∑ X, termG G rowGrp colGrp Wm g Y X := rfl

lemma inner_sum_eq (G : BipNet U W E R) (rowGrp : U → Γ) (colGrp : W → Γ) (Wm : Matrix E E S)
    (hW : G.IsBlockDiag rowGrp colGrp Wm) (X : E → Bool) (g : Γ) (e : E)
    (he : rowGrp (G.rowOf e) = g) :
    (∑ f : {f : E // colGrp (G.colOf f) = g}, if X f.1 then Wm e f.1 else 0) =
      ∑ f, if X f then Wm e f else 0 := by
  symm
  rw [← Fintype.sum_fiberwise (fun f => colGrp (G.colOf f)) (fun f => if X f then Wm e f else 0)]
  refine Fintype.sum_eq_single g fun g' hg' => ?_
  refine Finset.sum_eq_zero fun f _ => ?_
  have : Wm e f.1 = 0 := hW e f.1 (by rw [he, f.2]; exact Ne.symm hg')
  simp [this]

lemma summand_eq (G : BipNet U W E R) (rowGrp : U → Γ) (colGrp : W → Γ) (Wm : Matrix E E S)
    (hW : G.IsBlockDiag rowGrp colGrp Wm) (Y X : E → Bool) :
    algebraMap R S (G.rowProd Y * G.colProd X) * ∏ e, chi (Y e) (∑ f, if X f then Wm e f else 0) =
      ∏ g, termG G rowGrp colGrp Wm g (fun e => Y e.1) (fun f => X f.1) := by
  have hA : G.rowProd Y = ∏ g, ∏ u : {u : U // rowGrp u = g}, G.rowTable u.1 (fun e => Y e.1) :=
    (Fintype.prod_fiberwise rowGrp (fun u => G.rowTable u (fun e => Y e.1))).symm
  have hB : G.colProd X = ∏ g, ∏ w : {w : W // colGrp w = g}, G.colTable w.1 (fun f => X f.1) :=
    (Fintype.prod_fiberwise colGrp (fun w => G.colTable w (fun f => X f.1))).symm
  have hC : ∏ e, chi (Y e) (∑ f, if X f then Wm e f else 0) =
      ∏ g, ∏ e : {e : E // rowGrp (G.rowOf e) = g},
        chi (Y e.1) (∑ f : {f : E // colGrp (G.colOf f) = g}, if X f.1 then Wm e.1 f.1 else 0) := by
    rw [← Fintype.prod_fiberwise (fun e => rowGrp (G.rowOf e))
      (fun e => chi (Y e) (∑ f, if X f then Wm e f else 0))]
    refine Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun e _ => ?_
    rw [inner_sum_eq G rowGrp colGrp Wm hW X g e.1 e.2]
  rw [hA, hB, hC, ← Finset.prod_mul_distrib, map_prod, ← Finset.prod_mul_distrib]
  rfl

lemma bij_aux (G : BipNet U W E R) (rowGrp : U → Γ) (colGrp : W → Γ) :
    Function.Bijective (fun (q : (E → Bool) × (E → Bool)) (g : Γ) =>
      (((fun e => q.1 e.1) : {e : E // rowGrp (G.rowOf e) = g} → Bool),
        ((fun f => q.2 f.1) : {f : E // colGrp (G.colOf f) = g} → Bool))) := by
  constructor
  · intro q q' h
    refine Prod.ext (funext fun e => ?_) (funext fun e => ?_)
    · exact congrFun (congrArg Prod.fst (congrFun h (rowGrp (G.rowOf e)))) ⟨e, rfl⟩
    · exact congrFun (congrArg Prod.snd (congrFun h (colGrp (G.colOf e)))) ⟨e, rfl⟩
  · intro P
    refine ⟨(fun e => (P (rowGrp (G.rowOf e))).1 ⟨e, rfl⟩,
      fun f => (P (colGrp (G.colOf f))).2 ⟨f, rfl⟩), ?_⟩
    funext g
    refine Prod.ext (funext fun e => ?_) (funext fun f => ?_)
    · obtain ⟨e, he⟩ := e
      subst he
      rfl
    · obtain ⟨f, hf⟩ := f
      subst hf
      rfl

lemma step1 (G : BipNet U W E R) (rowGrp : U → Γ) (colGrp : W → Γ) (Wm : Matrix E E S) :
    ∑ Y : E → Bool, ∑ X : E → Bool,
        ∏ g, termG G rowGrp colGrp Wm g (fun e => Y e.1) (fun f => X f.1)
      = ∑ q : (E → Bool) × (E → Bool),
          ∏ g, termG G rowGrp colGrp Wm g (fun e => q.1 e.1) (fun f => q.2 f.1) :=
  (Fintype.sum_prod_type' (fun (Y X : E → Bool) =>
    ∏ g, termG G rowGrp colGrp Wm g (fun e => Y e.1) (fun f => X f.1))).symm

lemma step2 (G : BipNet U W E R) (rowGrp : U → Γ) (colGrp : W → Γ) (Wm : Matrix E E S) :
    ∑ q : (E → Bool) × (E → Bool),
          ∏ g, termG G rowGrp colGrp Wm g (fun e => q.1 e.1) (fun f => q.2 f.1)
      = ∑ P : (∀ g : Γ, ({e : E // rowGrp (G.rowOf e) = g} → Bool) ×
            ({f : E // colGrp (G.colOf f) = g} → Bool)),
          ∏ g, termG G rowGrp colGrp Wm g (P g).1 (P g).2 :=
  Fintype.sum_bijective _ (bij_aux G rowGrp colGrp)
    (fun q : (E → Bool) × (E → Bool) =>
      ∏ g, termG G rowGrp colGrp Wm g (fun e => q.1 e.1) (fun f => q.2 f.1))
    (fun P : (∀ g : Γ, ({e : E // rowGrp (G.rowOf e) = g} → Bool) ×
            ({f : E // colGrp (G.colOf f) = g} → Bool)) =>
      ∏ g, termG G rowGrp colGrp Wm g (P g).1 (P g).2)
    (fun _ => rfl)

lemma step3 (G : BipNet U W E R) (rowGrp : U → Γ) (colGrp : W → Γ) (Wm : Matrix E E S) :
    ∑ P : (∀ g : Γ, ({e : E // rowGrp (G.rowOf e) = g} → Bool) ×
            ({f : E // colGrp (G.colOf f) = g} → Bool)),
          ∏ g, termG G rowGrp colGrp Wm g (P g).1 (P g).2
      = ∏ g, ∑ p : ({e : E // rowGrp (G.rowOf e) = g} → Bool) ×
            ({f : E // colGrp (G.colOf f) = g} → Bool),
          termG G rowGrp colGrp Wm g p.1 p.2 :=
  (Fintype.prod_sum (fun g (p : ({e : E // rowGrp (G.rowOf e) = g} → Bool) ×
      ({f : E // colGrp (G.colOf f) = g} → Bool)) =>
    termG G rowGrp colGrp Wm g p.1 p.2)).symm

lemma step4 (G : BipNet U W E R) (rowGrp : U → Γ) (colGrp : W → Γ) (Wm : Matrix E E S) :
    ∏ g, ∑ p : ({e : E // rowGrp (G.rowOf e) = g} → Bool) ×
            ({f : E // colGrp (G.colOf f) = g} → Bool),
          termG G rowGrp colGrp Wm g p.1 p.2
      = ∏ g, G.PhiGroup rowGrp colGrp g Wm :=
  Finset.prod_congr rfl fun g _ =>
    (Fintype.sum_prod_type' (termG G rowGrp colGrp Wm g)).trans
      (phiGroup_eq G rowGrp colGrp g Wm).symm

lemma block_diag (G : BipNet U W E R) (rowGrp : U → Γ) (colGrp : W → Γ) (Wm : Matrix E E S)
    (hW : G.IsBlockDiag rowGrp colGrp Wm) :
    G.PhiAt Wm = ∏ g, G.PhiGroup rowGrp colGrp g Wm := by
  rw [phiAt_eq]
  have h0 : (∑ Y : E → Bool, ∑ X : E → Bool, algebraMap R S (G.rowProd Y * G.colProd X) *
      ∏ e, chi (Y e) (∑ f, if X f then Wm e f else 0)) =
      ∑ Y : E → Bool, ∑ X : E → Bool,
        ∏ g, termG G rowGrp colGrp Wm g (fun e => Y e.1) (fun f => X f.1) :=
    Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun X _ =>
      summand_eq G rowGrp colGrp Wm hW Y X
  exact h0.trans ((step1 G rowGrp colGrp Wm).trans ((step2 G rowGrp colGrp Wm).trans
    ((step3 G rowGrp colGrp Wm).trans (step4 G rowGrp colGrp Wm))))

end blocks

end P2M_001c1d8a

open P2M_001c1d8a in
theorem solution {U W E R : Type*} [Fintype U] [Fintype W] [Fintype E]
    [DecidableEq E] [CommRing R] (G : BipNet U W E R) :
    (G.Phi.totalDegree ≤ Fintype.card E ∧ G.PhiAt (1 : Matrix E E R) = G.Z) ∧
    (∀ {Γ S : Type*} [Fintype Γ] [DecidableEq Γ] [CommRing S] [Algebra R S]
        (rowGrp : U → Γ) (colGrp : W → Γ) (Wm : Matrix E E S),
        G.IsBlockDiag rowGrp colGrp Wm →
        G.PhiAt Wm = ∏ g, G.PhiGroup rowGrp colGrp g Wm) := by
  refine ⟨⟨deg_bound G, phiAt_one G⟩, ?_⟩
  intro Γ S _ _ _ _ rowGrp colGrp Wm hW
  exact block_diag G rowGrp colGrp Wm hW

#print axioms solution
