-- Prove2me | Definitions.hex_5b.hex_fd.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_EqOffBound
-- name    : Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_EqOffBound
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:55:59.563167+00:00
-- url     : https://prove2.me/theorems/5bfda71e-b676-5406-b617-efcd8e418bfb
-- title:
--   Eq Off Bound
-- statement:
--   Definitions and structural lemmas for Eq Off Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/BoundedHalfModels/EqOffBound.lean

import Definitions.hex_98.hex_25.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_RecursiveLatticeMembership_ModelXiNZOf
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open scoped BigOperators
namespace Formalism.L2.PairingIndexBounds.Rec
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.PairingIndexBounds.Mv Formalism.L2.Th1.H Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
def matI {R : Type} [CommRing R] [IsDedekindDomain R] {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) {m n : Type} (y : Matrix m n K) : Matrix m n (v.adicCompletion K) :=
  y.map (algebraMap K (v.adicCompletion K))
def LowB {R K : Type} [CommRing R] [Field K] [Algebra R K] {m n : Type} (d : R) (M : Set (Matrix m n K)) : Prop :=
  ∀ A : Matrix m n R, (algebraMap R K d) • A.map (algebraMap R K) ∈ M
def ClosChar : Prop :=
  ∀ (R : Type) [CommRing R] [IsDedekindDomain R] (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) (m n : Type) [Fintype m] [Fintype n] (M : Submodule R (Matrix m n K)) (d : R),
    d ≠ 0 → LowB d (M : Set (Matrix m n K)) → ∀ y : Matrix m n K,
      (matI v y ∈ closure (matI v '' (M : Set (Matrix m n K))) ↔ ∃ s : R, s ∉ v.asIdeal ∧ s • y ∈ M)
def ApproxLow : Prop :=
  ∀ (R : Type) [CommRing R] [IsDedekindDomain R] (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) (m n : Type) [Fintype m] [Fintype n] (M M' : Submodule R (Matrix m n K)) (d : R),
    d ≠ 0 → LowB d (M' : Set (Matrix m n K)) →
    ∀ z ∈ closure (matI v '' (M : Set (Matrix m n K))), ∃ A ∈ M,
      z - matI v A ∈ closure (matI v '' (M' : Set (Matrix m n K)))
def cO (D : D7) : 𝓞 D.host.E →+* 𝓞 D.host.E :=
  NumberField.RingOfIntegers.mapRingHom (D.host.conj : D.host.E →+* D.host.E)
def ccE (D : D7) (cc : Ideal (𝓞 D.host.K)) : Ideal (𝓞 D.host.E) :=
  Ideal.span {x | ∃ c ∈ cc, (x : D.host.E) = ((c : D.host.K) : D.host.E)}
def MM (D : D7) (cc : Ideal (𝓞 D.host.K)) {N N' : ℕ} (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E))
    (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)) : AddSubgroup (Matrix (Fin N') (Fin N) D.host.E) :=
  AddSubgroup.closure {y | ∃ c ∈ cc, ∃ A ∈ YYl D L L', y = ((c : D.host.K) : D.host.E) • A}
def Phi (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (N N' : ℕ) : Matrix (Fin N') (Fin N) D.host.E →+ VC D N N' where
  toFun y := δ • embV D (tor0 D cc δ) y
  map_zero' := by funext τ i j; simp [embV, tor0, embT]
  map_add' y z := by funext τ i j; simp [embV, tor0, embT, mul_add]
def sLat (D : D7) {N : ℕ} (u : D.host.E) (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) :
    Submodule (𝓞 D.host.E) (Fin N → D.host.E) :=
  L.map ((LinearMap.lsmul D.host.E (Fin N → D.host.E) u).restrictScalars (𝓞 D.host.E))
def sMod {R : Type} [CommRing R] {K : Type} [Field K] [Algebra R K] {m n : Type} (u : K)
    (M : Submodule R (Matrix m n K)) : Submodule R (Matrix m n K) :=
  M.map ((LinearMap.lsmul K (Matrix m n K) u).restrictScalars R)
def LaEqMap : Prop :=
  ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (N N' : ℕ) (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E))
    (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)),
    La D (tor0 D cc δ) L L' = (MM D cc L L').map (Phi D cc δ N N')
def PhiInj : Prop :=
  ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (N N' : ℕ), δ ≠ 0 → Function.Injective (Phi D cc δ N N')
def UnifElt : Prop :=
  ∀ (D : D7) (P : HeightOneSpectrum (𝓞 D.host.E)), SplitP D P →
    ∃ π : 𝓞 D.host.E, π ≠ 0 ∧ π ∈ P.asIdeal ∧ (∀ s : 𝓞 D.host.E, s ∉ P.asIdeal → IsCoprime s π) ∧ cO D π ∉ P.asIdeal
def CcLoc : Prop :=
  ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)), IsCurveIdeal D cc → ∀ P : HeightOneSpectrum (𝓞 D.host.E),
    ∃ γ : 𝓞 D.host.E, γ ≠ 0 ∧ γ ∈ ccE D cc ∧ ∃ t : 𝓞 D.host.E, t ∉ P.asIdeal ∧
      ∀ c ∈ ccE D cc, ∃ o : 𝓞 D.host.E, t * c = γ * o
def EqOffBound : Prop :=
  ∀ (D : D7) (P : HeightOneSpectrum (𝓞 D.host.E)) (π : 𝓞 D.host.E), π ∈ P.asIdeal →
    ∀ (N : ℕ) (L L₀ : Submodule (𝓞 D.host.E) (Fin N → D.host.E)), EqOff D P L L₀ →
      ∃ j : ℕ, (∀ x ∈ L, (π * cO D π) ^ j • x ∈ L₀) ∧ ∀ x ∈ L₀, (π * cO D π) ^ j • x ∈ L
def YYBound : Prop :=
  ∀ (D : D7) (w : 𝓞 D.host.E) (N N' : ℕ) (L L₀ : Submodule (𝓞 D.host.E) (Fin N → D.host.E))
    (L' L₀' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)),
    (∀ x ∈ L, w • x ∈ L₀) → (∀ x ∈ L₀', w • x ∈ L') →
      ∀ y ∈ YYl D L₀ L₀', (w * w) • y ∈ YYl D L L'
def UAdm : Prop :=
  ∀ (D : D7) (N N' : ℕ) (L₀ : Submodule (𝓞 D.host.E) (Fin N → D.host.E))
    (L₀' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)) (u : D.host.E), u * D.host.conj u = 1 →
    admitted D N N' L₀ L₀' → admitted D N N' L₀ (sLat D u L₀')
def UYY : Prop :=
  ∀ (D : D7) (N N' : ℕ) (L₀ : Submodule (𝓞 D.host.E) (Fin N → D.host.E))
    (L₀' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)) (u : D.host.E), u ≠ 0 →
    YYl D L₀ (sLat D u L₀') = sMod u (YYl D L₀ L₀')
def GoodDual : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (H : Sesq V) (A B Λ : AddSubgroup V), IsHerm H →
    (∀ x ∈ A, ∀ y ∈ A, ∃ m : ℤ, altE H x y = m) → (∀ x ∈ B, ∀ y ∈ B, ∃ m : ℤ, altE H x y = m) →
    Λ ≤ (Λ ⊓ A) ⊔ (Λ ⊓ B) → (∀ w : V, (∀ y ∈ Λ, ∃ b : ℤ, altE H w y = b) → w ∈ Λ) →
    (∀ a ∈ A, (∀ b ∈ B, b ∈ Λ → ∃ m : ℤ, altE H a b = m) → a ∈ Λ) ∧
    (∀ b ∈ B, (∀ a ∈ A, a ∈ Λ → ∃ m : ℤ, altE H a b = m) → b ∈ Λ)
def hatY {R : Type} [CommRing R] [IsDedekindDomain R] {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) {m n : Type} (Y : Submodule R (Matrix m n K)) :
    AddSubgroup (Matrix m n (v.adicCompletion K)) :=
  (Y.toAddSubgroup.map ((algebraMap K (v.adicCompletion K)).toAddMonoidHom.mapMatrix)).topologicalClosure
def GenHalves : Prop :=
  ∀ (R : Type) [CommRing R] [IsDedekindDomain R] (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) (m n : Type) [Fintype m] [Fintype n] (I : Ideal R) (γ t π πb : R) (n₀ : ℕ)
    (ι : Type) (Y₀ : Submodule R (Matrix m n K)) (Y : ι → Submodule R (Matrix m n K)),
    γ ≠ 0 → γ ∈ I → t ∉ v.asIdeal → (∀ c ∈ I, ∃ o : R, t * c = γ * o) →
    π ≠ 0 → π ∈ v.asIdeal → πb ∉ v.asIdeal → (∀ s : R, s ∉ v.asIdeal → IsCoprime s π) →
    (∃ d : R, d ≠ 0 ∧ LowB d (Y₀ : Set (Matrix m n K))) → (∀ i, ∃ d : R, d ≠ 0 ∧ LowB d (Y i : Set (Matrix m n K))) →
    (∀ i, ∀ y ∈ Y₀, (π * πb) ^ n₀ • y ∈ Y i) → (∀ i, ∀ y ∈ Y i, (π * πb) ^ n₀ • y ∈ Y₀) →
    ∀ i,
      let u : K := (algebraMap R K πb / algebraMap R K π) ^ n₀
      let MA := I • sMod u Y₀
      let MB := I • sMod u⁻¹ Y₀
      (∀ y ∈ I • Y i, ∃ a ∈ I • Y i ⊓ MA, ∃ b ∈ I • Y i ⊓ MB, y = a + b) ∧
      (∀ a ∈ MA, ∀ b ∈ MB, a + b ∈ I • Y i → a ∈ I • Y i) ∧
      (∀ a ∈ MA, a ∈ I • Y i ↔ matI v ((algebraMap R K γ)⁻¹ • a) ∈ hatY v (Y i)) ∧
      ((I • Y₀ ⊓ MA).toAddSubgroup.relIndex (I • Y i ⊓ MA).toAddSubgroup = (hatY v Y₀).relIndex (hatY v (Y i))) ∧
      ((I • Y i ⊓ MA).toAddSubgroup.relIndex (I • Y₀ ⊓ MA).toAddSubgroup = (hatY v (Y i)).relIndex (hatY v Y₀))
def MMeq : Prop :=
  ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (N N' : ℕ) (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E))
    (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)),
    MM D cc L L' = (ccE D cc • YYl D L L').toAddSubgroup
end Formalism.L2.PairingIndexBounds.Rec


