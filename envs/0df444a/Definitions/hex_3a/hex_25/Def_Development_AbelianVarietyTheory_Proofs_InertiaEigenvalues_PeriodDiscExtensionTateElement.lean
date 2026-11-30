-- Prove2me | Definitions.hex_3a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodDiscExtensionTateElement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodDiscExtensionTateElement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T13:05:10.047734+00:00
-- url     : https://prove2.me/theorems/3a25ba88-ed8e-4738-bd80-606493989c6c
-- title:
--   Period Disc Extension Tate Element
-- statement:
--   Definitions and structural lemmas for Period Disc Extension Tate Element, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PeriodDiscExtensionTateElement.lean

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HWL.Cmp
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct
section Act
variable {Qp LL : Type} [Field Qp] [Field LL] [Algebra Qp LL] (V : Type) [AddCommGroup V] [Module LL V]
  [Module Qp V] [IsScalarTower Qp LL V] (B : Type) [CommRing B] [Algebra Qp B]
def mulR : B →ₐ[Qp] Module.End LL (V ⊗[Qp] B) where
  toFun b := AlgebraTensorModule.map LinearMap.id (LinearMap.mulLeft Qp b)
  map_one' := by ext x y; simp
  map_mul' a b := by ext x y; simp [mul_assoc]
  map_zero' := by ext x y; simp
  map_add' a b := by ext x y; simp [add_mul, tmul_add]
  commutes' c := by
    ext x y
    simp [Algebra.algebraMap_eq_smul_one, smul_tmul']
def actS : LL ⊗[Qp] B →ₐ[LL] Module.End LL (V ⊗[Qp] B) :=
  Algebra.TensorProduct.lift (Algebra.ofId LL _) (mulR V B) (fun c _ => Algebra.commutes c _)
variable {V B}
end Act
def cz {L : Type} [CommRing L] (f : PowerSeries L) (k : ℤ) : L :=
  if 0 ≤ k then PowerSeries.coeff k.toNat f else 0
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n s : ℕ}
    {Γ : WGam PD LL O v n s}
def toL (O LL : Type) [CommRing O] [Field LL] [Algebra O LL] (n : ℕ) : LetA O n →+* LetA LL n :=
  RingHom.pi fun i => (PowerSeries.map (algebraMap O LL)).comp (Pi.evalRingHom (fun _ : ZMod n => PowerSeries O) i)
def cst {L : Type} [CommRing L] {n : ℕ} (c : ZMod n → L) : LetA L n := fun i => PowerSeries.C (c i)
open TensorProduct in
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : _root_.Formalism.WeaklyAdmissibleFiltrations.PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n s : ℕ}
    {Γ : _root_.GlobalTheory.HWL.WGam PD LL O v n s} in
theorem _root_.GlobalTheory.HWL.Cmp.hasSubst_γ (R : _root_.GlobalTheory.HWL.WSer Γ) (g : Γ.Gam) :
    PowerSeries.HasSubst (PowerSeries.map (algebraMap O LL) (R.γ₀ g PowerSeries.X)) := by
  refine PowerSeries.HasSubst.of_constantCoeff_zero' ?_
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, (R.γ₀_X g).1, map_zero]
open TensorProduct in
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : _root_.Formalism.WeaklyAdmissibleFiltrations.PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n s : ℕ}
    {Γ : _root_.GlobalTheory.HWL.WGam PD LL O v n s} in
theorem _root_.GlobalTheory.HWL.Cmp.hasSubst_φ (L : Type) [CommRing L] (p : ℕ) :
    PowerSeries.HasSubst ((1 + PowerSeries.X) ^ p - 1 : PowerSeries L) := by
  refine PowerSeries.HasSubst.of_constantCoeff_zero' ?_
  simp
def γL (R : WSer Γ) (g : Γ.Gam) : LetA LL n →ₐ[LL] LetA LL n :=
  letγ (PowerSeries.substAlgHom (hasSubst_γ R g))
def φL (L : Type) [CommRing L] (n p : ℕ) : LetA L n →ₐ[L] LetA L n :=
  letφ (PowerSeries.substAlgHom (hasSubst_φ L p))
structure Disc (R : WSer Γ) (b₀ : LetA O n →+* LL ⊗[Qp] B) (tS zS : BdR) where
  C : Subalgebra LL (LetA LL n)
  toL_mem : ∀ a, toL O LL n a ∈ C
  cst_mem : ∀ c : ZMod n → LL, cst c ∈ C
  γ_mem : ∀ g, ∀ a ∈ C, γL R g a ∈ C
  φ_mem : ∀ a ∈ C, φL LL n PD.p a ∈ C
  t : ↥C
  t_zero : ∀ i, PowerSeries.constantCoeff ((t : LetA LL n) i) = 0
  J : ↥C →ₐ[LL] LL ⊗[Qp] B
  J_toL : ∀ a, J ⟨toL O LL n a, toL_mem a⟩ = b₀ a
  J_φ : ∀ a : ↥C, J ⟨φL LL n PD.p a, φ_mem a a.2⟩ = Algebra.TensorProduct.map (AlgHom.id Qp LL) PD.φ (J a)
  J_γ : ∀ (g : G) (a : ↥C), J ⟨γL R (Γ.resΓ g) a, γ_mem _ a a.2⟩ =
    Algebra.TensorProduct.map (AlgHom.id Qp LL) ((PD.actB g).toAlgHom.restrictScalars Qp) (J a)
  tb : B
  tb_unit : IsUnit tb
  periodDiscJ_tateElement : J t = (1 : LL) ⊗ₜ[Qp] tb
  ι_tb : PD.ι tb = tS
  tS_mem : tS ∈ PD.Fil 1
  π_unit : IsUnit (b₀ letπ)
  letter : ∀ (i : ZMod n) (c : K₀),
    ((1 : LL) ⊗ₜ[Qp] algebraMap K₀ B c) * b₀ (letE i) = Γ.emb i c • b₀ (letE i)
  ex : ZMod n → LL → (↥C →ₐ[LL] PowerSeries LL)
  ex_toL : ∀ i ζ a, ex i ζ ⟨toL O LL n a, toL_mem a⟩ = R.lev i ζ a
  ex_cst : ∀ i ζ c, ex i ζ ⟨cst c, cst_mem c⟩ = PowerSeries.C (c i)
  numEx_t_eq_fifteen : ∀ i ζ, ex i ζ t = PowerSeries.X
  ex_γ : ∀ (g : Γ.Gam) (i : ZMod n) (ζ ζ' : LL) (j a : ℕ),
    IsPrimitiveRoot ζ (PD.p ^ j) → (j : WithTop ℚ) ≤ v (algebraMap O LL (Γ.χΓ g : O) - (a : LL)) →
    ζ' = ζ ^ a → ∀ f : ↥C,
    ex i ζ ⟨γL R g f, γ_mem g f f.2⟩ = PowerSeries.rescale (algebraMap O LL (Γ.χΓ g : O)) (ex i ζ' f)
  ex_φ : ∀ (i : ZMod n) (ζ : LL), (∃ j : ℕ, IsPrimitiveRoot ζ (PD.p ^ j)) → ∀ f : ↥C,
    ex i ζ ⟨φL LL n PD.p f, φ_mem f f.2⟩ = PowerSeries.rescale (PD.p : LL) (ex (i - 1) (ζ ^ PD.p) f)
  ex_one : ∀ (i : ZMod n) (f : ↥C) (w : ℕ), PowerSeries.X ^ w ∣ (f : LetA LL n) i →
    PowerSeries.X ^ w ∣ ex i 1 f
  taylor : ∀ (i : ZMod n) (ζ : LL) (ι : LL →ₐ[Qp] BdR), (∀ c : K₀, ι (Γ.emb i c) = algebraMap K₀ BdR c) →
    ι ζ = zS → ∀ (f : ↥C) (m : ℕ),
    Algebra.TensorProduct.productMap ι (PD.ι.restrictScalars Qp) (J f) -
      ∑ k ∈ Finset.range m, ι (PowerSeries.coeff k (ex i ζ f)) * tS ^ k ∈ PD.Fil (m : ℤ)
variable {R : WSer Γ} {Zl Ai : Type} [CommRing Zl] [CommRing Ai] [Algebra Zl O] [Algebra Zl Ai]
    {RW : Type} [CommRing RW] [Algebra O RW]
    {inclR : (O ⊗[Zl] Ai) →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : O ⊗[Zl] Ai}
    {I : WIo R (O ⊗[Zl] Ai) RW inclR φR gR πA} {E : WEt I} {zl : PowerSeries Zl →+* LetA O n}
structure IsPer (Mo : WN E zl) (b₀ : LetA O n →+* LL ⊗[Qp] B) (ιdR : Ai →+* BdR) (p1 : Ai)
    (βdR : ∀ T : LocLat G Qp LL O, TW (O ⊗[Zl] Ai) T →+ T.V ⊗[Qp] BdR)
    (bT : ∀ T : LocLat G Qp LL O, ↥(Mo.N T) →+ T.V ⊗[Qp] B) : Prop where
  tmul : ∀ (T : LocLat G Qp LL O) (a : O) (w : Ai) (t : ↥T.L.T),
    βdR T ((a ⊗ₜ[Zl] w) ⊗ₜ[O] t) = ((a • t : ↥T.L.T) : T.V) ⊗ₜ[Qp] ιdR w
  smul : ∀ T : LocLat G Qp LL O, IsCrys PD T.ρ → ∀ (a : LetA O n) (x : ↥(Mo.N T)),
    bT T (a • x) = actS T.V B (b₀ a) (bT T x)
  gal : ∀ T : LocLat G Qp LL O, IsCrys PD T.ρ → ∀ (g : G) (x : ↥(Mo.N T)),
    bT T ⟨E.γD T (Γ.resΓ g) (x : E.DD T), Mo.N_Γ T _ x x.2⟩ = actVB PD T.ρ g (bT T x)
  frob : ∀ T : LocLat G Qp LL O, IsCrys PD T.ρ → ∀ (x : ↥(Mo.N T)) (m : ℕ)
    (hx : R.Q ^ m • E.φD T (x : E.DD T) ∈ Mo.N T),
    bT T ⟨R.Q ^ m • E.φD T (x : E.DD T), hx⟩ =
      actS T.V B (b₀ (R.Q ^ m)) (φVB PD (LL := LL) (V := T.V) (bT T x))
  nat : ∀ {T T' : LocLat G Qp LL O} (f : LatHom T.L T'.L), IsCrys PD T.ρ → IsCrys PD T'.ρ →
    ∀ (x : ↥(Mo.N T)) (hx : E.map f (x : E.DD T) ∈ Mo.N T'),
    bT T' ⟨E.map f (x : E.DD T), hx⟩ = AlgebraTensorModule.map f.f (LinearMap.id : B →ₗ[Qp] B) (bT T x)
  dR : ∀ T : LocLat G Qp LL O, IsCrys PD T.ρ → ∀ (x : ↥(Mo.N T)) (k : ℕ) (y : TW (O ⊗[Zl] Ai) T),
    TWincl inclR T y = (inclR ((1 : O) ⊗ₜ[Zl] p1)) ^ k • E.jD T (x : E.DD T) →
    βdR T y = mulVR T (ιdR p1 ^ k) (ιV PD (LL := LL) (V := T.V) (bT T x))
end GlobalTheory.HWL.Cmp


