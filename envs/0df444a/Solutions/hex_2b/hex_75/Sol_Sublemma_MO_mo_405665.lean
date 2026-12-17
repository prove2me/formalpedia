-- Prove2me | solution 1 for Sublemma.MO.mo_405665
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T02:46:57.306006+00:00
-- url     : https://prove2.me/submissions/e3b30704-74bc-4ee1-bc2f-df7475f87500

import Mathlib
import Definitions.hex_7d.hex_48.Def_Sublemma_Rem_mo_405665

set_option autoImplicit false

open Problem
open CategoryTheory CochainComplex.HomComplex
universe u

-- Problem: Is there a Kunneth isomorphism for internal hom of chain complexes?
-- Upstream: statements/mo-405665.lean (declaration Problem.main)
-- Credit: @KoteevichBro

open CategoryTheory CochainComplex.HomComplex

namespace Mo405665Proof


variable {k : Type u} [Field k]

lemma proj_add_proj {E : Type u} [AddCommGroup E] [Module k E]
    {p q : Submodule k E} (h : IsCompl p q) (x : E) :
    (p.projectionOnto q h x : E) + (q.projectionOnto p h.symm x : E) = x := by
  have hx : x ∈ p ⊔ q := by rw [h.sup_eq_top]; trivial
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add, map_add, Submodule.projectionOnto_apply_of_mem_left h ha,
    Submodule.projectionOnto_apply_of_mem_right h hb,
    Submodule.projectionOnto_apply_of_mem_right h.symm ha,
    Submodule.projectionOnto_apply_of_mem_left h.symm hb]
  simp

lemma unit_neg_smul {M : Type*} [AddCommGroup M] (u : ℤˣ) (x : M) :
    (-u) • x = -(u • x) := by
  rw [Units.smul_def, Units.val_neg, neg_smul, ← Units.smul_def]

lemma map_unit_smul {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    (φ : M →ₗ[k] N) (u : ℤˣ) (x : M) :
    φ (u • x) = u • φ x := by
  rw [Units.smul_def, Units.smul_def, map_zsmul]

lemma negOnePow_smul_self {M : Type*} [AddCommGroup M] (n : ℤ) (x : M) :
    n.negOnePow • (n.negOnePow • x) = x := by
  rcases Int.units_eq_one_or n.negOnePow with h | h
  · rw [h, one_smul, one_smul]
  · rw [h, Units.smul_def, Units.smul_def]
    simp

lemma unit_smul_comm {M : Type*} [AddCommGroup M] [Module k M] (u : ℤˣ) (c : k) (x : M) :
    u • (c • x) = c • (u • x) := by
  rw [Units.smul_def, Units.smul_def, smul_comm]

/-- Convert a category-theoretic isomorphism in ModuleCat k into a k-linear equivalence. -/
noncomputable def isoToLinearEquiv {M N : ModuleCat.{u} k} (e : M ≅ N) : M ≃ₗ[k] N :=
  LinearEquiv.ofLinearMap e.hom.hom e.inv.hom
    (by
      ext x
      have h := congrArg (fun f : N ⟶ N => f x) e.inv_hom_id
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      exact h)
    (by
      ext x
      have h := congrArg (fun f : M ⟶ M => f x) e.hom_inv_id
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      exact h)

lemma d_comp_d_apply {C : CochainComplex (ModuleCat.{u} k) ℤ} (i j l : ℤ) (x : C.X i) :
    (C.d j l).hom ((C.d i j).hom x) = 0 := by
  change ((C.d i j) ≫ (C.d j l)) x = 0
  rw [C.d_comp_d i j l]
  rfl

lemma d_eqToHom_apply {C : CochainComplex (ModuleCat.{u} k) ℤ} {i i' j : ℤ}
    (h : i = i') (x : C.X i) :
    (C.d i' j).hom ((eqToHom (congrArg C.X h)).hom x) = (C.d i j).hom x := by
  subst h; simp

lemma eqToHom_eqToHom_apply {C : CochainComplex (ModuleCat.{u} k) ℤ} {i j : ℤ}
    (h₁ : i = j) (h₂ : j = i) (x : C.X j) :
    (eqToHom (congrArg C.X h₁)).hom ((eqToHom (congrArg C.X h₂)).hom x) = x := by
  subst h₁; simp

lemma eqToHom_v_apply {X Y : CochainComplex (ModuleCat.{u} k) ℤ} {n : ℤ}
    (f : Cochain X Y n) {p₁ p₂ q₁ q₂ : ℤ}
    (hp : p₁ = p₂) (hq : q₁ = q₂) (h₁ : p₁ + n = q₁) (h₂ : p₂ + n = q₂) (x : X.X p₂) :
    (f.v p₁ q₁ h₁).hom ((eqToHom (congrArg X.X hp.symm)).hom x) =
      (eqToHom (congrArg Y.X hq.symm)).hom ((f.v p₂ q₂ h₂).hom x) := by
  subst hp; subst hq; simp

/-- Concrete cycle submodule ker(d_i) of a cochain complex in degree i. -/
def cyc (C : CochainComplex (ModuleCat.{u} k) ℤ) (i : ℤ) : Submodule k (C.X i) :=
  LinearMap.ker (C.d i (i + 1)).hom

lemma d_apply_eq_zero_of_mem_cyc {C : CochainComplex (ModuleCat.{u} k) ℤ} {i j : ℤ}
    (hij : i + 1 = j) {x : C.X i} (hx : x ∈ cyc C i) : (C.d i j).hom x = 0 := by
  subst hij; exact hx

lemma mem_cyc_of_d_apply_eq_zero {C : CochainComplex (ModuleCat.{u} k) ℤ} {i j : ℤ}
    (hij : i + 1 = j) {x : C.X i} (hx : (C.d i j).hom x = 0) : x ∈ cyc C i := by
  subst hij; exact hx

/-- Differential d_{i-1} corestricted to cycles in degree i. -/
noncomputable def toCyc (C : CochainComplex (ModuleCat.{u} k) ℤ) (i : ℤ) :
    C.X (i - 1) →ₗ[k] cyc C i :=
  (C.d (i - 1) i).hom.codRestrict (cyc C i) fun x => by
    rw [cyc, LinearMap.mem_ker]
    exact d_comp_d_apply (i - 1) i (i + 1) x

/-- Concrete boundary submodule of cyc C i. -/
noncomputable def bdry (C : CochainComplex (ModuleCat.{u} k) ℤ) (i : ℤ) :
    Submodule k (cyc C i) :=
  LinearMap.range (toCyc C i)

lemma d_mem_bdry {C : CochainComplex (ModuleCat.{u} k) ℤ} (p : ℤ) (x : C.X p) :
    (⟨(C.d p (p + 1)).hom x, by
      rw [cyc, LinearMap.mem_ker]
      exact d_comp_d_apply p (p + 1) (p + 1 + 1) x⟩ : cyc C (p + 1)) ∈ bdry C (p + 1) := by
  refine ⟨(eqToHom (congrArg C.X (add_sub_cancel_right p 1).symm)).hom x, ?_⟩
  ext
  dsimp [toCyc]
  exact d_eqToHom_apply (add_sub_cancel_right p 1).symm x

/-- Concrete quotient description of degree-i homology of a cochain complex of k-vector spaces. -/
noncomputable def homologyEquivQuot (C : CochainComplex (ModuleCat.{u} k) ℤ) (i : ℤ) :
    C.homology i ≃ₗ[k] (cyc C i ⧸ bdry C i) :=
  isoToLinearEquiv
    (C.homologyIsoSc' (i - 1) i (i + 1) (by simp) (by simp) ≪≫
      (C.sc' (i - 1) i (i + 1)).moduleCatHomologyIso)

/-- Concrete data for a degreewise linear splitting of a cochain complex over a field. -/
structure ComplexSplit (C : CochainComplex (ModuleCat.{u} k) ℤ) where
  compZ : ∀ i : ℤ, Submodule k (C.X i)
  isComplZ : ∀ i : ℤ, IsCompl (cyc C i) (compZ i)
  compB : ∀ i : ℤ, Submodule k (cyc C i)
  isComplB : ∀ i : ℤ, IsCompl (bdry C i) (compB i)

/-- Every cochain complex over a field admits a degreewise linear splitting. -/
noncomputable def mkComplexSplit (C : CochainComplex (ModuleCat.{u} k) ℤ) : ComplexSplit C where
  compZ i := (Submodule.exists_isCompl (cyc C i)).choose
  isComplZ i := (Submodule.exists_isCompl (cyc C i)).choose_spec
  compB i := (Submodule.exists_isCompl (bdry C i)).choose
  isComplB i := (Submodule.exists_isCompl (bdry C i)).choose_spec

namespace ComplexSplit

variable {C : CochainComplex (ModuleCat.{u} k) ℤ} (S : ComplexSplit C)

noncomputable def pZ (i : ℤ) : C.X i →ₗ[k] cyc C i :=
  (cyc C i).projectionOnto (S.compZ i) (S.isComplZ i)

noncomputable def pC (i : ℤ) : C.X i →ₗ[k] S.compZ i :=
  (S.compZ i).projectionOnto (cyc C i) (S.isComplZ i).symm

noncomputable def pB (i : ℤ) : cyc C i →ₗ[k] bdry C i :=
  (bdry C i).projectionOnto (S.compB i) (S.isComplB i)

noncomputable def pH (i : ℤ) : cyc C i →ₗ[k] S.compB i :=
  (S.compB i).projectionOnto (bdry C i) (S.isComplB i).symm

lemma pZ_add_pC (i : ℤ) (x : C.X i) :
    ((S.pZ i x : C.X i) + (S.pC i x : C.X i)) = x :=
  proj_add_proj (S.isComplZ i) x

lemma pB_add_pH (i : ℤ) (z : cyc C i) :
    ((S.pB i z : cyc C i) + (S.pH i z : cyc C i)) = z :=
  proj_add_proj (S.isComplB i) z

lemma eqToHom_mem_compZ {i j : ℤ} (h : i = j) {x : C.X i} (hx : x ∈ S.compZ i) :
    (eqToHom (congrArg C.X h)).hom x ∈ S.compZ j := by
  subst h; simpa using hx

/-- The differential d_{i-1} : compZ (i - 1) -> range(d_{i-1}) is a k-linear equivalence. -/
noncomputable def dEquiv (i : ℤ) :
    S.compZ (i - 1) ≃ₗ[k] LinearMap.range (C.d (i - 1) i).hom := by
  refine LinearEquiv.ofBijective
    (((C.d (i - 1) i).hom.comp (S.compZ (i - 1)).subtype).codRestrict
      (LinearMap.range (C.d (i - 1) i).hom) (fun c => ⟨c.1, rfl⟩))
    ⟨?_, ?_⟩
  · intro c₁ c₂ h
    ext
    have hd : (C.d (i - 1) i).hom (c₁.1 - c₂.1) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Subtype.val h)
    have hmemZ : c₁.1 - c₂.1 ∈ cyc C (i - 1) :=
      mem_cyc_of_d_apply_eq_zero (sub_add_cancel i 1) hd
    have hmemC : c₁.1 - c₂.1 ∈ S.compZ (i - 1) := Submodule.sub_mem _ c₁.2 c₂.2
    have hzero : c₁.1 - c₂.1 = 0 :=
      Submodule.disjoint_def.mp (S.isComplZ (i - 1)).disjoint _ hmemZ hmemC
    exact sub_eq_zero.mp hzero
  · rintro ⟨y, x, rfl⟩
    refine ⟨S.pC (i - 1) x, ?_⟩
    ext
    dsimp
    have hdecomp := S.pZ_add_pC (i - 1) x
    have hz : (C.d (i - 1) i).hom (S.pZ (i - 1) x).1 = 0 :=
      d_apply_eq_zero_of_mem_cyc (sub_add_cancel i 1) (S.pZ (i - 1) x).2
    calc
      (C.d (i - 1) i).hom (S.pC (i - 1) x).1
          = (C.d (i - 1) i).hom ((S.pZ (i - 1) x).1 + (S.pC (i - 1) x).1) := by
              rw [map_add, hz, zero_add]
      _ = (C.d (i - 1) i).hom x := by rw [hdecomp]

/-- Projection from compB i to the concrete homology quotient is a k-linear equivalence. -/
noncomputable def hEquiv (i : ℤ) :
    S.compB i ≃ₗ[k] (cyc C i ⧸ bdry C i) := by
  refine LinearEquiv.ofBijective
    ((bdry C i).mkQ.comp (S.compB i).subtype)
    ⟨?_, ?_⟩
  · intro h₁ h₂ heq
    ext1
    have hsub : h₁.1 - h₂.1 ∈ bdry C i := by
      have h0 : (bdry C i).mkQ (h₁.1 - h₂.1) = 0 := by
        rw [map_sub]
        exact sub_eq_zero.mpr heq
      exact (Submodule.Quotient.mk_eq_zero _).mp h0
    have hmemH : h₁.1 - h₂.1 ∈ S.compB i := Submodule.sub_mem _ h₁.2 h₂.2
    exact sub_eq_zero.mp (Submodule.disjoint_def.mp (S.isComplB i).disjoint _ hsub hmemH)
  · intro q
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine ⟨S.pH i z, ?_⟩
    dsimp
    have hdecomp := S.pB_add_pH i z
    have hb : (bdry C i).mkQ (S.pB i z).1 = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (S.pB i z).2
    calc
      (bdry C i).mkQ (S.pH i z).1
          = (bdry C i).mkQ ((S.pB i z).1 + (S.pH i z).1) := by
              rw [map_add, hb, zero_add]
      _ = (bdry C i).mkQ z := by rw [hdecomp]

/-- A k-linear section of d_{i-1} : C.X (i - 1) -> range(d_{i-1}) landing in compZ (i - 1). -/
noncomputable def secB (i : ℤ) :
    LinearMap.range (C.d (i - 1) i).hom →ₗ[k] C.X (i - 1) :=
  (S.compZ (i - 1)).subtype.comp (S.dEquiv i).symm.toLinearMap

lemma d_secB (i : ℤ) (y : LinearMap.range (C.d (i - 1) i).hom) :
    (C.d (i - 1) i).hom (S.secB i y) = y.1 := by
  have h := (S.dEquiv i).apply_symm_apply y
  exact congrArg Subtype.val h

lemma secB_d_of_mem_compZ (i : ℤ) (c : S.compZ (i - 1)) :
    S.secB i ⟨(C.d (i - 1) i).hom c.1, ⟨c.1, rfl⟩⟩ = c.1 := by
  have h : (S.dEquiv i).symm (S.dEquiv i c) = c := (S.dEquiv i).symm_apply_apply c
  exact congrArg Subtype.val h

end ComplexSplit

/-- Cocycle condition on elements for a degree-n cochain f : Cochain X Y n. -/
lemma cocycle_apply {X Y : CochainComplex (ModuleCat.{u} k) ℤ} {n : ℤ}
    {f : Cochain X Y n} (hf : δ n (n + 1) f = 0) (p q q₁ q₂ : ℤ)
    (hpq : p + (n + 1) = q) (hq₁ : q₁ = q - 1) (hq₂ : p + 1 = q₂) (x : X.X p) :
    (Y.d q₁ q).hom ((f.v p q₁ (by omega)).hom x) =
      n.negOnePow • (f.v q₂ q (by omega)).hom ((X.d p q₂).hom x) := by
  have hv := δ_v (n := n) (m := n + 1) rfl f p q hpq q₁ q₂ hq₁ hq₂
  have h0 : (δ n (n + 1) f).v p q hpq = 0 := by rw [hf]; rfl
  rw [h0] at hv
  have happ := congrArg (fun φ : X.X p ⟶ Y.X q => φ x) hv.symm
  dsimp at happ
  have hneg : ((n + 1).negOnePow : ℤˣ) = -n.negOnePow := by
    rw [Int.negOnePow_add, Int.negOnePow_one]; simp
  rw [hneg, unit_neg_smul] at happ
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using happ)

/-- Coboundary evaluation on elements for a degree-(n-1) cochain g. -/
lemma coboundary_apply {X Y : CochainComplex (ModuleCat.{u} k) ℤ} {n : ℤ}
    (g : Cochain X Y (n - 1)) (p : ℤ) (x : X.X p) :
    ((δ (n - 1) n g).v p (p + n) rfl).hom x =
      (Y.d (p + n - 1) (p + n)).hom ((g.v p (p + n - 1) (by omega)).hom x) +
        n.negOnePow • (g.v (p + 1) (p + n) (by omega)).hom ((X.d p (p + 1)).hom x) := by
  have hv := δ_v (n := n - 1) (m := n) (sub_add_cancel n 1) g p (p + n) rfl (p + n - 1) (p + 1)
    (by omega) rfl
  have happ := congrArg (fun φ : X.X p ⟶ Y.X (p + n) => φ x) hv
  simpa using happ

/-- Degree-n cocycles directly inside Cochain X Y n (avoiding linearHomComplex unfolding). -/
noncomputable def kerDelta (X Y : CochainComplex (ModuleCat.{u} k) ℤ) (n : ℤ) :
    Submodule k (Cochain X Y n) :=
  LinearMap.ker (δ_hom k X Y n (n + 1))

/-- Differential δ_{n-1} corestricted to kerDelta X Y n. -/
noncomputable def toKerDelta (X Y : CochainComplex (ModuleCat.{u} k) ℤ) (n : ℤ) :
    Cochain X Y (n - 1) →ₗ[k] kerDelta X Y n :=
  (δ_hom k X Y (n - 1) n).codRestrict (kerDelta X Y n) fun g => by
    rw [kerDelta, LinearMap.mem_ker]
    exact δ_δ (n - 1) n (n + 1) g

/-- Degree-n coboundaries inside kerDelta X Y n. -/
noncomputable def imDelta (X Y : CochainComplex (ModuleCat.{u} k) ℤ) (n : ℤ) :
    Submodule k (kerDelta X Y n) :=
  LinearMap.range (toKerDelta X Y n)

lemma cocycle_maps_cyc {X Y : CochainComplex (ModuleCat.{u} k) ℤ} {n : ℤ}
    (f : kerDelta X Y n) (i : ℤ) (z : cyc X i) :
    (f.1.v i (i + n) rfl).hom z.1 ∈ cyc Y (i + n) := by
  rw [cyc, LinearMap.mem_ker]
  have hf : δ n (n + 1) f.1 = 0 := f.2
  rw [cocycle_apply hf i (i + n + 1) (i + n) (i + 1) (by omega) (by omega) rfl z.1]
  have hz : (X.d i (i + 1)).hom z.1 = 0 := z.2
  rw [hz, map_zero, smul_zero]

lemma cocycle_maps_bdry {X Y : CochainComplex (ModuleCat.{u} k) ℤ} {n : ℤ}
    (f : kerDelta X Y n) (i : ℤ) (b : cyc X i) (hb : b ∈ bdry X i) :
    (⟨(f.1.v i (i + n) rfl).hom b.1, cocycle_maps_cyc f i b⟩ : cyc Y (i + n)) ∈ bdry Y (i + n) := by
  obtain ⟨u, hu⟩ := hb
  have hf : δ n (n + 1) f.1 = 0 := f.2
  have hbu : (X.d (i - 1) i).hom u = b.1 := congrArg Subtype.val hu
  refine ⟨n.negOnePow • (f.1.v (i - 1) (i + n - 1) (by omega)).hom u, ?_⟩
  ext
  dsimp [toCyc]
  rw [map_unit_smul]
  have hc := cocycle_apply hf (i - 1) (i + n) (i + n - 1) i (by omega) (by omega)
    (sub_add_cancel i 1) u
  rw [hc, hbu, negOnePow_smul_self]

/-- Degreewise induced linear map on concrete homology quotients from a degree-n cocycle. -/
noncomputable def cocycleToQuot (X Y : CochainComplex (ModuleCat.{u} k) ℤ) (n : ℤ)
    (f : kerDelta X Y n) (i : ℤ) :
    (cyc X i ⧸ bdry X i) →ₗ[k] (cyc Y (i + n) ⧸ bdry Y (i + n)) :=
  (bdry X i).liftQ
    ((bdry Y (i + n)).mkQ.comp
      (((f.1.v i (i + n) rfl).hom.comp (cyc X i).subtype).codRestrict (cyc Y (i + n))
        (fun z => cocycle_maps_cyc f i z)))
    (by
      intro b hb
      rw [LinearMap.mem_ker]
      exact (Submodule.Quotient.mk_eq_zero _).mpr (cocycle_maps_bdry f i b hb))

/-- Linear map from degree-n cocycles to the product of Hom(H^i X, H^{i+n} Y). -/
noncomputable def phiRaw (X Y : CochainComplex (ModuleCat.{u} k) ℤ) (n : ℤ) :
    kerDelta X Y n →ₗ[k]
      (∀ i : ℤ, (cyc X i ⧸ bdry X i) →ₗ[k] (cyc Y (i + n) ⧸ bdry Y (i + n))) where
  toFun := cocycleToQuot X Y n
  map_add' _ _ := by
    ext i z
    rfl
  map_smul' _ _ := by
    ext i z
    rfl

/-- phiRaw vanishes on coboundaries. -/
lemma imDelta_le_ker_phiRaw (X Y : CochainComplex (ModuleCat.{u} k) ℤ) (n : ℤ) :
    imDelta X Y n ≤ LinearMap.ker (phiRaw X Y n) := by
  rintro f ⟨g, rfl⟩
  rw [LinearMap.mem_ker]
  ext i z
  dsimp [phiRaw, cocycleToQuot]
  rw [Submodule.Quotient.mk_eq_zero]
  refine ⟨(g.v i (i + n - 1) (by omega)).hom z.1, ?_⟩
  ext
  dsimp [toCyc]
  have hcb := coboundary_apply g i z.1
  have hz : (X.d i (i + 1)).hom z.1 = 0 := z.2
  rw [hz, map_zero, smul_zero, add_zero] at hcb
  exact hcb.symm

/-- Underlying function of phiMap on the cochain cohomology quotient. -/
noncomputable def phiFun (X Y : CochainComplex (ModuleCat.{u} k) ℤ) (n : ℤ) :
    (kerDelta X Y n ⧸ imDelta X Y n) →
    (∀ i : ℤ, (cyc X i ⧸ bdry X i) →ₗ[k] (cyc Y (i + n) ⧸ bdry Y (i + n))) :=
  Quotient.lift (phiRaw X Y n) fun f₁ f₂ h => by
    have heq : (imDelta X Y n).mkQ f₁ = (imDelta X Y n).mkQ f₂ := Quotient.sound h
    have h0' : (imDelta X Y n).mkQ (f₁ - f₂) = 0 := by rw [map_sub, heq, sub_self]
    have hsub : f₁ - f₂ ∈ imDelta X Y n := (Submodule.Quotient.mk_eq_zero _).mp h0'
    have hker : phiRaw X Y n (f₁ - f₂) = 0 := imDelta_le_ker_phiRaw X Y n hsub
    ext i z
    have h0 := congrArg (fun ψ => ψ i ((bdry X i).mkQ z)) hker
    change (bdry Y (i + n)).mkQ ⟨((f₁.1 - f₂.1).v i (i + n) rfl).hom z.1,
      cocycle_maps_cyc (f₁ - f₂) i z⟩ = 0 at h0
    have hsub_val : (⟨((f₁.1 - f₂.1).v i (i + n) rfl).hom z.1,
        cocycle_maps_cyc (f₁ - f₂) i z⟩ : cyc Y (i + n)) =
        ⟨(f₁.1.v i (i + n) rfl).hom z.1, cocycle_maps_cyc f₁ i z⟩ -
        ⟨(f₂.1.v i (i + n) rfl).hom z.1, cocycle_maps_cyc f₂ i z⟩ := by
      ext; simp
    rw [hsub_val, map_sub, sub_eq_zero] at h0
    exact h0

lemma phiFun_mk (X Y : CochainComplex (ModuleCat.{u} k) ℤ) (n : ℤ) (f : kerDelta X Y n) :
    phiFun X Y n ((imDelta X Y n).mkQ f) = phiRaw X Y n f := rfl

/-- Induced k-linear map from concrete cochain cohomology to the product of Hom spaces. -/
noncomputable def phiMap (X Y : CochainComplex (ModuleCat.{u} k) ℤ) (n : ℤ) :
    (kerDelta X Y n ⧸ imDelta X Y n) →ₗ[k]
    (∀ i : ℤ, (cyc X i ⧸ bdry X i) →ₗ[k] (cyc Y (i + n) ⧸ bdry Y (i + n))) where
  toFun := phiFun X Y n
  map_add' q₁ q₂ := by
    obtain ⟨f₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
    obtain ⟨f₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
    change phiFun X Y n ((imDelta X Y n).mkQ (f₁ + f₂)) =
      phiFun X Y n ((imDelta X Y n).mkQ f₁) + phiFun X Y n ((imDelta X Y n).mkQ f₂)
    rw [phiFun_mk, phiFun_mk, phiFun_mk]
    ext i z
    rfl
  map_smul' c q := by
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change phiFun X Y n ((imDelta X Y n).mkQ (c • f)) =
      c • phiFun X Y n ((imDelta X Y n).mkQ f)
    rw [phiFun_mk, phiFun_mk]
    ext i z
    rfl

lemma bdry_val_mem_range {C : CochainComplex (ModuleCat.{u} k) ℤ} {i : ℤ} (b : bdry C i) :
    b.1.1 ∈ LinearMap.range (C.d (i - 1) i).hom := by
  obtain ⟨u, hu⟩ := b.2
  exact ⟨u, congrArg Subtype.val hu⟩

lemma phiMap_injective (X Y : CochainComplex (ModuleCat.{u} k) ℤ) (n : ℤ) :
    Function.Injective (phiMap X Y n) := by
  let SX := mkComplexSplit X
  let SY := mkComplexSplit Y
  intro q₁ q₂ heq
  obtain ⟨f₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
  obtain ⟨f₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
  have hq : phiMap X Y n ((imDelta X Y n).mkQ (f₁ - f₂)) = 0 := by
    ext i z
    have h1 := congrArg (fun ψ => ψ i ((bdry X i).mkQ z)) heq
    change (bdry Y (i + n)).mkQ ⟨((f₁.1 - f₂.1).v i (i + n) rfl).hom z.1,
      cocycle_maps_cyc (f₁ - f₂) i z⟩ = 0
    have hsub_val : (⟨((f₁.1 - f₂.1).v i (i + n) rfl).hom z.1,
        cocycle_maps_cyc (f₁ - f₂) i z⟩ : cyc Y (i + n)) =
        ⟨(f₁.1.v i (i + n) rfl).hom z.1, cocycle_maps_cyc f₁ i z⟩ -
        ⟨(f₂.1.v i (i + n) rfl).hom z.1, cocycle_maps_cyc f₂ i z⟩ := by
      ext; simp
    rw [hsub_val, map_sub, sub_eq_zero]
    exact h1
  suffices h : (imDelta X Y n).mkQ (f₁ - f₂) = 0 by
    rw [map_sub, sub_eq_zero] at h
    exact h
  generalize f₁ - f₂ = f at hq ⊢
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hf : δ n (n + 1) f.1 = 0 := f.2
  have hzero : ∀ (i : ℤ) (z : cyc X i),
      (f.1.v i (i + n) rfl).hom z.1 ∈ LinearMap.range (Y.d (i + n - 1) (i + n)).hom := by
    intro i z
    have hqi := congrFun hq i
    have hqz := congrArg (fun φ => φ ((bdry X i).mkQ z)) hqi
    have hqz' : (bdry Y (i + n)).mkQ ⟨(f.1.v i (i + n) rfl).hom z.1, cocycle_maps_cyc f i z⟩ = 0 :=
      hqz
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hqz'
    obtain ⟨w, hw⟩ := hqz'
    exact ⟨w, congrArg Subtype.val hw⟩
  let gB (i : ℤ) : X.X i →ₗ[k] Y.X (i + (n - 1)) :=
    { toFun := fun x =>
        n.negOnePow •
          (f.1.v (i - 1) (i + (n - 1)) (by omega)).hom
            (SX.secB i ⟨(SX.pB i (SX.pZ i x)).1.1, bdry_val_mem_range _⟩)
      map_add' := fun x₁ x₂ => by
        have harg : (⟨(SX.pB i (SX.pZ i (x₁ + x₂))).1.1, bdry_val_mem_range _⟩ :
            LinearMap.range (X.d (i - 1) i).hom) =
            ⟨(SX.pB i (SX.pZ i x₁)).1.1, bdry_val_mem_range _⟩ +
            ⟨(SX.pB i (SX.pZ i x₂)).1.1, bdry_val_mem_range _⟩ := by
          ext; simp [map_add]
        rw [harg, map_add, map_add, smul_add]
      map_smul' := fun c x => by
        dsimp
        have harg : (⟨(SX.pB i (SX.pZ i (c • x))).1.1, bdry_val_mem_range _⟩ :
            LinearMap.range (X.d (i - 1) i).hom) =
            c • ⟨(SX.pB i (SX.pZ i x)).1.1, bdry_val_mem_range _⟩ := by
          ext; simp [map_smul]
        rw [harg, map_smul, map_smul, unit_smul_comm] }
  let gH (i : ℤ) : X.X i →ₗ[k] Y.X (i + (n - 1)) :=
    { toFun := fun x =>
        (eqToHom (congrArg Y.X (by omega : i + n - 1 = i + (n - 1)))).hom
          (SY.secB (i + n) ⟨(f.1.v i (i + n) rfl).hom (SX.pH i (SX.pZ i x)).1.1,
            hzero i (SX.pH i (SX.pZ i x)).1⟩)
      map_add' := fun x₁ x₂ => by
        have harg : (⟨(f.1.v i (i + n) rfl).hom (SX.pH i (SX.pZ i (x₁ + x₂))).1.1,
            hzero i (SX.pH i (SX.pZ i (x₁ + x₂))).1⟩ :
            LinearMap.range (Y.d (i + n - 1) (i + n)).hom) =
            ⟨(f.1.v i (i + n) rfl).hom (SX.pH i (SX.pZ i x₁)).1.1, hzero i _⟩ +
            ⟨(f.1.v i (i + n) rfl).hom (SX.pH i (SX.pZ i x₂)).1.1, hzero i _⟩ := by
          ext; simp [map_add]
        rw [harg, map_add, map_add]
      map_smul' := fun c x => by
        dsimp
        have harg : (⟨(f.1.v i (i + n) rfl).hom (SX.pH i (SX.pZ i (c • x))).1.1,
            hzero i (SX.pH i (SX.pZ i (c • x))).1⟩ :
            LinearMap.range (Y.d (i + n - 1) (i + n)).hom) =
            c • ⟨(f.1.v i (i + n) rfl).hom (SX.pH i (SX.pZ i x)).1.1, hzero i _⟩ := by
          ext; simp [map_smul]
        rw [harg, map_smul, map_smul] }
  let g : Cochain X Y (n - 1) :=
    Cochain.mk fun p q hpq =>
      ModuleCat.ofHom (gB p + gH p) ≫ eqToHom (congrArg Y.X hpq)
  have hg_eval : ∀ (i j : ℤ) (hij : i + (n - 1) = j) (y : X.X i),
      (g.v i j hij).hom y = (eqToHom (congrArg Y.X hij)).hom (gB i y + gH i y) := by
    intro i j hij y
    rfl
  refine ⟨g, ?_⟩
  ext1
  change δ (n - 1) n g = f.1
  ext p q hpq x
  subst hpq
  change ((δ (n - 1) n g).v p (p + n) rfl).hom x = (f.1.v p (p + n) rfl).hom x
  rw [coboundary_apply g p x]
  let z := SX.pZ p x
  let b := SX.pB p z
  let h := SX.pH p z
  let c := SX.pC p x
  have hx_decomp : b.1.1 + h.1.1 + c.1 = x := by
    have h1 : b.1.1 + h.1.1 = z.1 := congrArg Subtype.val (SX.pB_add_pH p z)
    rw [h1]
    exact SX.pZ_add_pC p x
  have hterm1 : (Y.d (p + n - 1) (p + n)).hom ((g.v p (p + n - 1) (by omega)).hom x) =
      (f.1.v p (p + n) rfl).hom b.1.1 + (f.1.v p (p + n) rfl).hom h.1.1 := by
    rw [hg_eval p (p + n - 1) (by omega) x, map_add, map_add]
    congr 1
    · rw [d_eqToHom_apply (by omega : p + (n - 1) = p + n - 1)]
      dsimp [gB]
      rw [map_unit_smul]
      have hcoc := cocycle_apply hf (p - 1) (p + n) (p + (n - 1)) p (by omega) (by omega)
        (sub_add_cancel p 1) (SX.secB p ⟨b.1.1, bdry_val_mem_range b⟩)
      rw [hcoc, SX.d_secB p, negOnePow_smul_self]
    · dsimp [gH]
      rw [eqToHom_eqToHom_apply (by omega : p + (n - 1) = p + n - 1)
        (by omega : p + n - 1 = p + (n - 1)), SY.d_secB (p + n)]
  have hterm2 : n.negOnePow • (g.v (p + 1) (p + n) (by omega)).hom ((X.d p (p + 1)).hom x) =
      (f.1.v p (p + n) rfl).hom c.1 := by
    have hdx : (X.d p (p + 1)).hom x = (X.d p (p + 1)).hom c.1 := by
      rw [← hx_decomp, map_add, map_add]
      have hz1 : (X.d p (p + 1)).hom b.1.1 = 0 := b.1.2
      have hz2 : (X.d p (p + 1)).hom h.1.1 = 0 := h.1.2
      rw [hz1, hz2, add_zero, zero_add]
    rw [hdx, hg_eval (p + 1) (p + n) (by omega)]
    have hmemZ : (X.d p (p + 1)).hom c.1 ∈ cyc X (p + 1) := by
      rw [cyc, LinearMap.mem_ker]
      exact d_comp_d_apply p (p + 1) (p + 1 + 1) c.1
    have hpZ_eq : SX.pZ (p + 1) ((X.d p (p + 1)).hom c.1) = ⟨(X.d p (p + 1)).hom c.1, hmemZ⟩ :=
      Submodule.projectionOnto_apply_of_mem_left (SX.isComplZ (p + 1)) hmemZ
    have hmemB : (⟨(X.d p (p + 1)).hom c.1, hmemZ⟩ : cyc X (p + 1)) ∈ bdry X (p + 1) :=
      d_mem_bdry p c.1
    have hpB_eq : (SX.pB (p + 1) (SX.pZ (p + 1) ((X.d p (p + 1)).hom c.1))).1.1 =
        (X.d p (p + 1)).hom c.1 := by
      rw [hpZ_eq]
      have := Submodule.projectionOnto_apply_of_mem_left (SX.isComplB (p + 1)) hmemB
      exact congrArg (fun t => t.1.1) this
    have hpH_eq : SX.pH (p + 1) (SX.pZ (p + 1) ((X.d p (p + 1)).hom c.1)) = 0 := by
      rw [hpZ_eq]
      exact Submodule.projectionOnto_apply_of_mem_right (SX.isComplB (p + 1)).symm hmemB
    have hgH0 : gH (p + 1) ((X.d p (p + 1)).hom c.1) = 0 := by
      dsimp [gH]
      have harg0 : (⟨(f.1.v (p + 1) ((p + 1) + n) rfl).hom
          (SX.pH (p + 1) (SX.pZ (p + 1) ((X.d p (p + 1)).hom c.1))).1.1, hzero _ _⟩ :
          LinearMap.range (Y.d ((p + 1) + n - 1) ((p + 1) + n)).hom) = 0 := by
        ext; rw [hpH_eq]; simp
      rw [harg0, map_zero, map_zero]
    have hsec_eq :
        (f.1.v ((p + 1) - 1) ((p + 1) + (n - 1)) (by omega)).hom
          (SX.secB (p + 1)
            ⟨(SX.pB (p + 1) (SX.pZ (p + 1) ((X.d p (p + 1)).hom c.1))).1.1,
              bdry_val_mem_range _⟩) =
        (eqToHom (congrArg Y.X (by omega : p + n = (p + 1) + (n - 1)))).hom
          ((f.1.v p (p + n) rfl).hom c.1) := by
      have hp1 : (p + 1) - 1 = p := add_sub_cancel_right p 1
      let c' : X.X ((p + 1) - 1) := (eqToHom (congrArg X.X hp1.symm)).hom c.1
      have hc' : c' ∈ SX.compZ ((p + 1) - 1) := SX.eqToHom_mem_compZ hp1.symm c.2
      have hd_c' : (X.d ((p + 1) - 1) (p + 1)).hom c' = (X.d p (p + 1)).hom c.1 :=
        d_eqToHom_apply hp1.symm c.1
      have hsub : (⟨(SX.pB (p + 1) (SX.pZ (p + 1) ((X.d p (p + 1)).hom c.1))).1.1,
          bdry_val_mem_range _⟩ : LinearMap.range (X.d ((p + 1) - 1) (p + 1)).hom) =
        ⟨(X.d ((p + 1) - 1) (p + 1)).hom c', ⟨c', rfl⟩⟩ := by
        ext; exact hpB_eq.trans hd_c'.symm
      rw [hsub, SX.secB_d_of_mem_compZ (p + 1) ⟨c', hc'⟩]
      exact eqToHom_v_apply f.1 hp1 (by omega : (p + 1) + (n - 1) = p + n) (by omega) rfl c.1
    rw [hgH0, add_zero]
    dsimp [gB]
    rw [hsec_eq, map_unit_smul,
      eqToHom_eqToHom_apply (by omega : (p + 1) + (n - 1) = p + n)
        (by omega : p + n = (p + 1) + (n - 1)),
      negOnePow_smul_self]
  rw [hterm1, hterm2, ← map_add, ← map_add, hx_decomp]

lemma phiMap_surjective (X Y : CochainComplex (ModuleCat.{u} k) ℤ) (n : ℤ) :
    Function.Surjective (phiMap X Y n) := by
  let SX := mkComplexSplit X
  let SY := mkComplexSplit Y
  intro α
  let fMap (i : ℤ) : X.X i →ₗ[k] Y.X (i + n) :=
    (cyc Y (i + n)).subtype.comp
      ((SY.compB (i + n)).subtype.comp
        ((SY.hEquiv (i + n)).symm.toLinearMap.comp
          ((α i).comp ((bdry X i).mkQ.comp (SX.pZ i)))))
  let f : Cochain X Y n :=
    Cochain.mk fun p q hpq =>
      ModuleCat.ofHom (fMap p) ≫ eqToHom (congrArg Y.X hpq)
  have hf : δ n (n + 1) f = 0 := by
    ext p q hpq x
    have hq : p + n + 1 = q := by omega
    subst hq
    have hv := δ_v (n := n) (m := n + 1) rfl f p (p + n + 1) (by omega) (p + n) (p + 1)
      (by omega) rfl
    have happ := congrArg (fun φ : X.X p ⟶ Y.X (p + n + 1) => φ x) hv
    change ((δ n (n + 1) f).v p (p + n + 1) hpq).hom x = 0
    rw [show ((δ n (n + 1) f).v p (p + n + 1) hpq).hom x =
        (Y.d (p + n) (p + n + 1)).hom ((f.v p (p + n) rfl).hom x) +
          (n + 1).negOnePow • (f.v (p + 1) (p + n + 1) (by omega)).hom ((X.d p (p + 1)).hom x)
        by simpa using happ]
    have h1 : (Y.d (p + n) (p + n + 1)).hom ((f.v p (p + n) rfl).hom x) = 0 := by
      have hf0 : (f.v p (p + n) rfl).hom x = fMap p x := by simp [f]
      rw [hf0]
      exact ((SY.hEquiv (p + n)).symm (α p ((bdry X p).mkQ (SX.pZ p x)))).1.2
    have h2 : (f.v (p + 1) (p + n + 1) (by omega)).hom ((X.d p (p + 1)).hom x) = 0 := by
      have hfev : (f.v (p + 1) (p + n + 1) (by omega)).hom ((X.d p (p + 1)).hom x) =
          (eqToHom (congrArg Y.X (by omega : (p + 1) + n = p + n + 1))).hom
            (fMap (p + 1) ((X.d p (p + 1)).hom x)) := rfl
      rw [hfev]
      have hmemZ : (X.d p (p + 1)).hom x ∈ cyc X (p + 1) := by
        rw [cyc, LinearMap.mem_ker]
        exact d_comp_d_apply p (p + 1) (p + 1 + 1) x
      have hpZ_eq : SX.pZ (p + 1) ((X.d p (p + 1)).hom x) = ⟨(X.d p (p + 1)).hom x, hmemZ⟩ :=
        Submodule.projectionOnto_apply_of_mem_left (SX.isComplZ (p + 1)) hmemZ
      have hmemB : (⟨(X.d p (p + 1)).hom x, hmemZ⟩ : cyc X (p + 1)) ∈ bdry X (p + 1) :=
        d_mem_bdry p x
      have hmk0 : (Submodule.Quotient.mk (SX.pZ (p + 1) ((X.d p (p + 1)).hom x)) :
          cyc X (p + 1) ⧸ bdry X (p + 1)) = 0 := by
        rw [hpZ_eq]
        exact (Submodule.Quotient.mk_eq_zero _).mpr hmemB
      dsimp [fMap]
      rw [hmk0]
      simp
    rw [h1, h2, smul_zero, add_zero]
  refine ⟨(imDelta X Y n).mkQ ⟨f, hf⟩, ?_⟩
  ext i z
  dsimp [phiMap, phiRaw, cocycleToQuot]
  have hf0 : (f.v i (i + n) rfl).hom z.1 = fMap i z.1 := by simp [f]
  have hpZ_eq : SX.pZ i z.1 = z :=
    Submodule.projectionOnto_apply_of_mem_left (SX.isComplZ i) z.2
  have hval : (⟨(f.v i (i + n) rfl).hom z.1, cocycle_maps_cyc ⟨f, hf⟩ i z⟩ : cyc Y (i + n)) =
      ((SY.hEquiv (i + n)).symm (α i ((bdry X i).mkQ z))).1 := by
    ext
    dsimp only
    rw [hf0]
    dsimp [fMap]
    rw [hpZ_eq]
  change (bdry Y (i + n)).mkQ ⟨(f.v i (i + n) rfl).hom z.1, cocycle_maps_cyc ⟨f, hf⟩ i z⟩ =
    α i ((bdry X i).mkQ z)
  rw [hval]
  exact (SY.hEquiv (i + n)).apply_symm_apply (α i ((bdry X i).mkQ z))

/-- Main concrete equivalence between degree-n cochain cohomology and the product
of linear map spaces on concrete homology quotients. -/
noncomputable def concreteKunneth (X Y : CochainComplex (ModuleCat.{u} k) ℤ) (n : ℤ) :
    (kerDelta X Y n ⧸ imDelta X Y n) ≃ₗ[k]
    (∀ i : ℤ, (cyc X i ⧸ bdry X i) →ₗ[k] (cyc Y (i + n) ⧸ bdry Y (i + n))) :=
  LinearEquiv.ofBijective (phiMap X Y n) ⟨phiMap_injective X Y n, phiMap_surjective X Y n⟩

/-- Bridge between cycles of linearHomComplex and kerDelta. -/
noncomputable def cycEquivKerDelta (X Y : CochainComplex (ModuleCat.{u} k) ℤ) (n : ℤ) :
    cyc (Problem.linearHomComplex X Y) n ≃ₗ[k] kerDelta X Y n where
  toFun f := ⟨f.1, f.2⟩
  invFun f := ⟨f.1, f.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Bridge between concrete cohomology quotients of linearHomComplex and kerDelta / imDelta. -/
noncomputable def homComplexQuotEquiv (X Y : CochainComplex (ModuleCat.{u} k) ℤ) (n : ℤ) :
    (cyc (Problem.linearHomComplex X Y) n ⧸
      bdry (Problem.linearHomComplex X Y) n) ≃ₗ[k]
    (kerDelta X Y n ⧸ imDelta X Y n) :=
  LinearEquiv.ofLinearMap
    ((bdry (Problem.linearHomComplex X Y) n).liftQ
      ((imDelta X Y n).mkQ.comp (cycEquivKerDelta X Y n).toLinearMap)
      (by
        rintro f ⟨g, rfl⟩
        rw [LinearMap.mem_ker]
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨g, rfl⟩))
    ((imDelta X Y n).liftQ
      ((bdry (Problem.linearHomComplex X Y) n).mkQ.comp
        (cycEquivKerDelta X Y n).symm.toLinearMap)
      (by
        rintro f ⟨g, rfl⟩
        rw [LinearMap.mem_ker]
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨g, rfl⟩))
    (by
      ext f
      rfl)
    (by
      ext f
      rfl)

/-- Transport the concrete Kunneth equivalence to abstract HomologicalComplex.homology. -/
noncomputable def mainEquiv (X Y : CochainComplex (ModuleCat.{u} k) ℤ) (n : ℤ) :
    ((Problem.linearHomComplex X Y).homology n) ≃ₗ[k]
      (∀ i : ℤ, (X.homology i) →ₗ[k] (Y.homology (i + n))) :=
  (homologyEquivQuot (Problem.linearHomComplex X Y) n).trans <|
    (homComplexQuotEquiv X Y n).trans <|
      (concreteKunneth X Y n).trans <|
        LinearEquiv.piCongrRight fun i =>
          LinearEquiv.arrowCongr
            (homologyEquivQuot X i).symm
            (homologyEquivQuot Y (i + n)).symm

end Mo405665Proof

theorem solution : ∀ (k : Type u) [Field k] (X Y : CochainComplex (ModuleCat.{u} k) ℤ)
    (n : ℤ),
    Nonempty (((linearHomComplex X Y).homology n) ≃ₗ[k]
      (∀ i : ℤ, (X.homology i) →ₗ[k] (Y.homology (i + n)))) := by
  intro k _ X Y n
  exact ⟨Mo405665Proof.mainEquiv X Y n⟩
