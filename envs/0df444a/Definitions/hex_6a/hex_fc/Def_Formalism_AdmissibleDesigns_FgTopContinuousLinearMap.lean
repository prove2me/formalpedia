-- Prove2me | Definitions.hex_6a.hex_fc.Def_Formalism_AdmissibleDesigns_FgTopContinuousLinearMap
-- name    : Formalism_AdmissibleDesigns_FgTopContinuousLinearMap
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-02T18:35:03.786435+00:00
-- url     : https://prove2.me/theorems/6afc451c-c9d2-5e12-9757-9a35bd18839a
-- title:
--   Fg Top Continuous Linear Map
-- statement:
--   Definitions and structural lemmas for Fg Top Continuous Linear Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/FgTopContinuousLinearMap.lean

import Definitions.hex_ee.hex_40.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremThirdForms
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply


set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
namespace Formalism.MainNotions.N.KLat
open Matrix
open Formalism.NG Formalism.RepresentationBoundsCohomology.LOC Formalism.RepresentationBoundsCohomology.FIN Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology ReciprocityTheory.Gal
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff FracTop IsFGTop)
section Gen
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {n : Type} [Fintype n] [DecidableEq n]
def matK (A : Matrix n n O) : Matrix n n (FractionRing O) := A.map (algebraMap O (FractionRing O))
theorem matK_mul (A B : Matrix n n O) : matK (A * B) = matK A * matK B := by
  exact Matrix.map_mul
theorem matK_one : matK (1 : Matrix n n O) = 1 := by
  exact Matrix.map_one _ (map_zero _) (map_one _)
theorem matK_transpose (A : Matrix n n O) : matK Aᵀ = (matK A)ᵀ := rfl
theorem matK_mulVec (A : Matrix n n O) (v : n → FractionRing O) (a : n) :
    (matK A *ᵥ v) a = ∑ j, A a j • v j := by
  simp only [matK, Matrix.mulVec, dotProduct, Matrix.map_apply, Algebra.smul_def]
theorem matK_mulVec_alg (A : Matrix n n O) (y : n → O) :
    matK A *ᵥ (fun a => algebraMap O (FractionRing O) (y a)) =
      fun a => algebraMap O (FractionRing O) ((A *ᵥ y) a) := by
  funext a
  simp only [matK, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]
variable {Γ : Type} [Group Γ]
def repV (M : Γ →* Matrix n n O) : Representation O Γ (n → FractionRing O) where
  toFun g := (Matrix.mulVecLin (matK (M g))).restrictScalars O
  map_one' := by
    refine LinearMap.ext fun v => ?_
    simp [matK_one]
  map_mul' g h := by
    refine LinearMap.ext fun v => ?_
    simp [matK_mul, Matrix.mulVec_mulVec]
theorem repV_apply (M : Γ →* Matrix n n O) (g : Γ) (v : n → FractionRing O) :
    repV M g v = matK (M g) *ᵥ v := rfl
def repV' (ε : Γ →* Oˣ) (M : Γ →* Matrix n n O) : Representation O Γ (n → FractionRing O) where
  toFun g := ((ε g : Oˣ) : O) • (Matrix.mulVecLin (matK (M g⁻¹)ᵀ)).restrictScalars O
  map_one' := by
    refine LinearMap.ext fun v => ?_
    simp [matK_one]
  map_mul' g h := by
    refine LinearMap.ext fun v => ?_
    simp only [map_mul, Units.val_mul, LinearMap.smul_apply,
      LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply, Module.End.mul_apply, Matrix.mulVec_smul, smul_smul]
    rw [_root_.mul_inv_rev, map_mul, Matrix.transpose_mul, matK_mul, ← Matrix.mulVec_mulVec]
theorem repV'_apply (ε : Γ →* Oˣ) (M : Γ →* Matrix n n O) (g : Γ) (v : n → FractionRing O) :
    repV' ε M g v = ((ε g : Oˣ) : O) • (matK (M g⁻¹)ᵀ *ᵥ v) := rfl
def repL' (ε : Γ →* Oˣ) (M : Γ →* Matrix n n O) : Representation O Γ (n → O) where
  toFun g := ((ε g : Oˣ) : O) • Matrix.mulVecLin (M g⁻¹)ᵀ
  map_one' := by
    refine LinearMap.ext fun v => ?_
    simp
  map_mul' g h := by
    refine LinearMap.ext fun v => ?_
    simp only [map_mul, Units.val_mul, LinearMap.smul_apply,
      Matrix.mulVecLin_apply, Module.End.mul_apply, Matrix.mulVec_smul, smul_smul]
    rw [_root_.mul_inv_rev, map_mul, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
def pairStd : (n → FractionRing O) →ₗ[O] (n → FractionRing O) →ₗ[O] FractionRing O :=
  LinearMap.mk₂ O (fun x y => x ⬝ᵥ y) (fun x x' y => add_dotProduct x x' y)
    (fun c x y => smul_dotProduct c x y) (fun x y y' => dotProduct_add x y y')
    (fun c x y => dotProduct_smul c x y)
theorem pairStd_apply (x y : n → FractionRing O) : pairStd x y = x ⬝ᵥ y := rfl
def latT : Submodule O (n → FractionRing O) :=
  Submodule.pi Set.univ (fun _ => (1 : Submodule O (FractionRing O)))
theorem mem_latT (x : n → FractionRing O) :
    x ∈ (latT : Submodule O (n → FractionRing O)) ↔ ∃ y : n → O, x = fun a => algebraMap O _ (y a) := by
  simp only [latT, Submodule.mem_pi, Set.mem_univ, true_implies, Submodule.mem_one]
  constructor
  · intro h
    choose y hy using h
    exact ⟨y, funext fun a => (hy a).symm⟩
  · rintro ⟨y, rfl⟩ a
    exact ⟨y a, rfl⟩
theorem latT_stable (M : Γ →* Matrix n n O) : StableUnder (repV M) (latT : Submodule O (n → FractionRing O)) := by
  intro g x hx
  obtain ⟨y, rfl⟩ := (mem_latT x).1 hx
  refine (mem_latT _).2 ⟨M g *ᵥ y, ?_⟩
  rw [repV_apply, matK_mulVec_alg]
theorem matK_inv_mul (M : Γ →* Matrix n n O) (g : Γ) : matK (M g⁻¹) * matK (M g) = 1 := by
  rw [← matK_mul, ← map_mul, inv_mul_cancel, map_one, matK_one]
theorem eq_pairStd (ε : Γ →* Oˣ) (M : Γ →* Matrix n n O) : EquivPair ε (repV M) (repV' ε M) pairStd := by
  intro g x f
  rw [pairStd_apply, pairStd_apply, repV_apply, repV'_apply, dotProduct_smul, matK_transpose,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, matK_inv_mul, Matrix.one_mulVec]
section Top
variable [TopologicalSpace O] [TopologicalSpace (FractionRing O)]
  [IsTopologicalAddGroup (FractionRing O)] [ContinuousSMul O (FractionRing O)] [TopologicalSpace Γ]
theorem contAction_repV' (ε : Γ →* Oˣ) (M : Γ →* Matrix n n O)
    (hε : Continuous fun g => ((ε g : Oˣ) : O)) (hM : ∀ a b, Continuous fun g => M g⁻¹ b a) :
    ContAction (repV' ε M) := by
  show Continuous fun p : Γ × (n → FractionRing O) => repV' ε M p.1 p.2
  refine continuous_pi fun a => ?_
  simp only [repV'_apply, Pi.smul_apply, matK_mulVec]
  refine (hε.comp continuous_fst).smul ?_
  refine continuous_finset_sum _ fun j _ => ?_
  exact ((hM a j).comp continuous_fst).smul ((continuous_apply j).comp continuous_snd)
theorem cont_pairStd [ContinuousMul (FractionRing O)] :
    Continuous fun p : (n → FractionRing O) × (n → FractionRing O) => pairStd p.1 p.2 := by
  simp only [pairStd_apply, dotProduct]
  exact continuous_finset_sum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)
def datStd (hK : ContinuousMul (FractionRing O)) (ε : Γ →* Oˣ) (M : Γ →* Matrix n n O)
    (hε : Continuous fun g => ((ε g : Oˣ) : O)) (hM : ∀ a b, Continuous fun g => M g⁻¹ b a) :
    LatData O Γ (n → FractionRing O) (n → FractionRing O) where
  ε := ε
  ρT := repV M
  ρT' := repV' ε M
  bT := pairStd
  T := latT
  stT := latT_stable M
  eqT := eq_pairStd ε M
  contT' := contAction_repV' ε M hε hM
  contbT := haveI := hK; cont_pairStd
  inv := 0
  invF := 0
end Top
end Gen
section Iso
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {n : Type} [Fintype n] [DecidableEq n]
def vMap : (n → O) →ₗ[O] dualLat (pairStd (O := O) (n := n)) latT where
  toFun y := ⟨fun a => algebraMap O (FractionRing O) (y a), by
    intro x hx
    obtain ⟨z, rfl⟩ := (mem_latT x).1 hx
    refine Submodule.mem_one.2 ⟨∑ a, z a * y a, ?_⟩
    simp [pairStd_apply, dotProduct, map_sum, map_mul]⟩
  map_add' y y' := Subtype.ext (funext fun a => by simp)
  map_smul' c y := Subtype.ext (funext fun a => by simp [Algebra.smul_def])
theorem unit_mem_latT (a : n) :
    (fun j => if a = j then (1 : FractionRing O) else 0) ∈ (latT : Submodule O (n → FractionRing O)) := by
  refine (mem_latT _).2 ⟨fun j => if a = j then 1 else 0, funext fun j => ?_⟩
  by_cases h : a = j <;> simp [h]
theorem vMap_bij : Function.Bijective (vMap (O := O) (n := n)) := by
  constructor
  · intro y y' h
    funext a
    have h' := congrFun (congrArg Subtype.val h) a
    exact IsFractionRing.injective O (FractionRing O) h'
  · rintro ⟨f, hf⟩
    have h : ∀ a, ∃ y : O, algebraMap O (FractionRing O) y = f a := by
      intro a
      have h1 := hf _ (unit_mem_latT a)
      rw [pairStd_apply] at h1
      simpa [dotProduct, Submodule.mem_one] using h1
    choose y hy using h
    exact ⟨y, Subtype.ext (funext fun a => hy a)⟩
def vStd : (n → O) ≃ₗ[O] dualLat (pairStd (O := O) (n := n)) latT :=
  LinearEquiv.ofBijective vMap vMap_bij
def uStd : (n → KO O) ≃ₗ[O] (n → FractionRing O) ⧸ (latT : Submodule O (n → FractionRing O)) :=
  (Submodule.quotientPi (fun _ : n => (1 : Submodule O (FractionRing O)))).symm
def gamStd : (n → O) →ₗ[O] (n → KO O) →ₗ[O] KO O :=
  LinearMap.mk₂ O (fun t m => ∑ a, t a • m a)
    (fun t t' m => by simp [add_smul, Finset.sum_add_distrib])
    (fun c t m => by simp [Finset.smul_sum, mul_smul])
    (fun t m m' => by simp [smul_add, Finset.sum_add_distrib])
    (fun c t m => by simp [Finset.smul_sum, smul_comm c])
end Iso
section RL
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [TopologicalSpace O] [TopologicalSpace (FractionRing O)]
  [IsTopologicalAddGroup (FractionRing O)] [ContinuousSMul O (FractionRing O)]
  {n : Type} [Fintype n] [DecidableEq n] {Γ : Type} [Group Γ] [TopologicalSpace Γ]
end RL
section Cont
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [TopologicalSpace O]
end Cont
section H1K
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] {V : Type} [AddCommGroup V] [Module O V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [TopologicalSpace O] [ContinuousSMul O V] [Module (FractionRing O) V] [IsScalarTower O (FractionRing O) V]
  (ρ : Representation O Γ V) (hcs : ContinuousConstSMul (FractionRing O) V)
  (hρ : ∀ g (c : FractionRing O) v, ρ g (c • v) = c • ρ g v)
def cocyclesFractionSubspace : Submodule (FractionRing O) (Γ → V) where
  carrier := {f | f ∈ Z1 ρ}
  zero_mem' := (Z1 ρ).zero_mem
  add_mem' ha hb := (Z1 ρ).add_mem ha hb
  smul_mem' c f hf := by
    have := hcs
    refine ⟨hf.1.const_smul c, fun g h => ?_⟩
    simp only [Pi.smul_apply, hf.2 g h, smul_add, hρ]
def zsm (c : FractionRing O) : Z1 ρ →ₗ[O] Z1 ρ where
  toFun z := ⟨c • (z : Γ → V), (cocyclesFractionSubspace ρ hcs hρ).smul_mem c z.2⟩
  map_add' z z' := Subtype.ext (smul_add c _ _)
  map_smul' o z := Subtype.ext (by
    funext g
    show c • (o • (z : Γ → V) g) = o • (c • (z : Γ → V) g)
    rw [← algebraMap_smul (FractionRing O) o ((z : Γ → V) g),
      ← algebraMap_smul (FractionRing O) o (c • (z : Γ → V) g), smul_smul, smul_smul, mul_comm])
theorem zsm_B (c : FractionRing O) :
    (B1 ρ).comap (Z1 ρ).subtype ≤ ((B1 ρ).comap (Z1 ρ).subtype).comap (zsm ρ hcs hρ c) := by
  intro z hz
  simp only [Submodule.mem_comap, Submodule.coe_subtype] at hz ⊢
  obtain ⟨v, hv⟩ := hz
  refine ⟨c • v, ?_⟩
  rw [show ((zsm ρ hcs hρ c z : Z1 ρ) : Γ → V) = c • (z : Γ → V) from rfl, ← hv]
  funext g
  simp [d0, hρ, smul_sub]
def smulH1FractionField : SMul (FractionRing O) (H1 ρ) :=
  ⟨fun c => Submodule.mapQ _ _ (zsm ρ hcs hρ c) (zsm_B ρ hcs hρ c)⟩
def cocyclesToH1 : cocyclesFractionSubspace ρ hcs hρ →+ H1 ρ where
  toFun z := Submodule.Quotient.mk ⟨z.1, z.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl
def moduleH1FractionField : Module (FractionRing O) (H1 ρ) :=
  letI := smulH1FractionField ρ hcs hρ
  Function.Surjective.module (FractionRing O) (cocyclesToH1 ρ hcs hρ)
    (by
      intro x
      induction x using Submodule.Quotient.induction_on with
      | H z => exact ⟨⟨z.1, z.2⟩, rfl⟩)
    (fun _ _ => rfl)
end H1K
section Spec
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [TopologicalSpace O] [TopologicalSpace (FractionRing O)]
  [IsTopologicalAddGroup (FractionRing O)] [ContinuousSMul O (FractionRing O)]
  {X' d : Type} [Fintype d] [DecidableEq d] {R' : Subalgebra O (X' → Matrix d d (FractionRing O))}
  {Tc : Type} [CommRing Tc] [Algebra Tc R']
  {Ek Ω : Type} [Field Ek] [Field Ω] [Algebra Ek Ω]
  (r : (Ω ≃ₐ[Ek] Ω) →* R') (χ : (Ω ≃ₐ[Ek] Ω) →* Tcˣ) {t : ℕ} (bl : d → Fin (t + 1))
  (ρk : ∀ k : Fin (t + 1), R' →ₐ[O] Matrix {a // bl a = k} {a // bl a = k} O)
  (ε : (Ω ≃ₐ[Ek] Ω) →* Oˣ) (Aw : ℕ → ValuationSubring Ω)
def uHom : (Ω ≃ₐ[Ek] Ω) →* R' where
  toFun := uElt r χ
  map_one' := uElt_one r χ
  map_mul' := uElt_mul r χ
def M0 : (Ω ≃ₐ[Ek] Ω) →* Matrix {a // bl a = 0} {a // bl a = 0} O :=
  (ρk 0).toRingHom.toMonoidHom.comp (uHom r χ)
def Mw (w : ℕ) : decs Ek Aw w →* Matrix {a // bl a = 0} {a // bl a = 0} O :=
  (M0 r χ bl ρk).comp (decs Ek Aw w).subtype
def epsW (w : ℕ) : decs Ek Aw w →* Oˣ := ε.comp (decs Ek Aw w).subtype
def rho2 : Representation O (Ω ≃ₐ[Ek] Ω) ({a // bl a = 0} → O) := repL' ε (M0 r χ bl ρk)
abbrev VT (_w : ℕ) : Type := {a // bl a = 0} → FractionRing O
def Dat (hK : ContinuousMul (FractionRing O)) (hε : Continuous fun g => ((ε g : Oˣ) : O))
    (hM : ∀ a b, Continuous fun g => M0 r χ bl ρk g a b) (w : ℕ) :
    LatData O (decs Ek Aw w) (VT (O := O) bl w) (VT (O := O) bl w) :=
  datStd (Γ := decs Ek Aw w) hK (epsW ε Aw w) (Mw r χ bl ρk Aw w)
    (hε.comp continuous_subtype_val)
    (fun a b => (hM b a).comp (continuous_subtype_val.comp continuous_inv))
def blkEquiv : blockRestrictedRepresentationType bl ρk 0 ≃ₗ[O] ({a // bl a = 0} → KO O) where
  toFun m := m
  invFun m := m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
variable (hK : ContinuousMul (FractionRing O)) (hε : Continuous fun g => ((ε g : Oˣ) : O))
    (hM : ∀ a b, Continuous fun g => M0 r χ bl ρk g a b)
def uD (w : ℕ) : blockRestrictedRepresentationType bl ρk 0 ≃ₗ[O] (VT (O := O) bl w ⧸ (Dat r χ bl ρk ε Aw hK hε hM w).T) :=
  (blkEquiv bl ρk).trans uStd
def vD (w : ℕ) : ({a // bl a = 0} → O) ≃ₗ[O] (Dat r χ bl ρk ε Aw hK hε hM w).T' := vStd
def gam : ({a // bl a = 0} → O) →ₗ[O] blockRestrictedRepresentationType bl ρk 0 →ₗ[O] KO O :=
  gamStd.compl₂ (blkEquiv bl ρk).toLinearMap
end Spec
section Cont2
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [TopologicalSpace O]
variable [TopologicalSpace (FractionRing O)] [IsTopologicalAddGroup (FractionRing O)] [ContinuousSMul O (FractionRing O)]
  {X' d : Type} [Fintype d] [DecidableEq d] {R' : Subalgebra O (X' → Matrix d d (FractionRing O))}
  [TopologicalSpace R'] [IsTopologicalAddGroup R']
  {Tc : Type} [CommRing Tc] [Algebra Tc R']
  {Ek Ω : Type} [Field Ek] [Field Ω] [Algebra Ek Ω]
  (r : (Ω ≃ₐ[Ek] Ω) →* R') (χ : (Ω ≃ₐ[Ek] Ω) →* Tcˣ) {t : ℕ} (bl : d → Fin (t + 1))
  (ρk : ∀ k : Fin (t + 1), R' →ₐ[O] Matrix {a // bl a = k} {a // bl a = k} O)
end Cont2
section Clauses
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [TopologicalSpace O] [TopologicalSpace (FractionRing O)]
  [IsTopologicalAddGroup (FractionRing O)] [ContinuousSMul O (FractionRing O)]
  {X' d : Type} [Fintype d] [DecidableEq d] {R' : Subalgebra O (X' → Matrix d d (FractionRing O))}
  {Tc : Type} [CommRing Tc] [Algebra Tc R']
  {Ek Ω : Type} [Field Ek] [Field Ω] [Algebra Ek Ω]
  (r : (Ω ≃ₐ[Ek] Ω) →* R') (χ : (Ω ≃ₐ[Ek] Ω) →* Tcˣ) {t : ℕ} (bl : d → Fin (t + 1))
  (ρk : ∀ k : Fin (t + 1), R' →ₐ[O] Matrix {a // bl a = k} {a // bl a = k} O)
  (ε : (Ω ≃ₐ[Ek] Ω) →* Oˣ) (Aw : ℕ → ValuationSubring Ω)
  (hK : ContinuousMul (FractionRing O)) (hε : Continuous fun g => ((ε g : Oˣ) : O))
  (hM : ∀ a b, Continuous fun g => M0 r χ bl ρk g a b)
theorem csK (h : ContinuousMul (FractionRing O)) :
    ContinuousConstSMul (FractionRing O) ({a // bl a = 0} → FractionRing O) := by
  haveI := h
  infer_instance
def modT (w : ℕ) : Module (FractionRing O) (H1 (Dat r χ bl ρk ε Aw hK hε hM w).ρT) :=
  moduleH1FractionField _ (csK bl hK) (fun g c v => Matrix.mulVec_smul _ c v)
theorem repV'_smul {Γ : Type} [Group Γ] {n : Type} [Fintype n] [DecidableEq n] (ε' : Γ →* Oˣ)
    (M : Γ →* Matrix n n O) (g : Γ) (c : FractionRing O) (v : n → FractionRing O) :
    repV' ε' M g (c • v) = c • repV' ε' M g v := by
  rw [repV'_apply, repV'_apply, Matrix.mulVec_smul, smul_comm]
def modT' (w : ℕ) : Module (FractionRing O) (H1 (Dat r χ bl ρk ε Aw hK hε hM w).ρT') :=
  moduleH1FractionField _ (csK bl hK) (repV'_smul _ _)
end Clauses
section Inputs
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [TopologicalSpace O]
  {Ek Ω : Type} [Field Ek] [NumberField Ek] [Field Ω] [Algebra Ek Ω] [IsAlgClosure Ek Ω]
end Inputs
end Formalism.MainNotions.N.KLat


