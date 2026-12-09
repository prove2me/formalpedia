-- Prove2me | Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_Columns_LevelZeroComparisonBijective
-- name    : Formalism_LocalToGlobal_Columns_LevelZeroComparisonBijective
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-09T00:10:08.350083+00:00
-- url     : https://prove2.me/theorems/10ad3298-39e1-55c6-89e9-301eb2b55262
-- title:
--   Level Zero Comparison Bijective
-- statement:
--   Definitions and structural lemmas for Level Zero Comparison Bijective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/LevelZeroComparisonBijective.lean

import Definitions.hex_01.hex_e9.Def_Formalism_LocalToGlobal_Columns_DilYStab
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Theorems.hex_38.hex_03.Thm_Formalism_ELL_VeluCoordinateMaps_mem
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_d8.hex_53.Thm_Formalism_LT_LTL_uniq
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
section Zero
variable {X : Fields} {Pr : Primes X} {R : Ranks} {W : Wts X Pr.Word R} {Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {u : Pr.Word} {m2 : ℕ}
attribute [local instance] ptYAct
variable (Λ L) in

structure Step0Hyp : Prop where
  uniq : ∀ b b' : L.β 0, b = b'
  levG : ∀ b, L.levG 0 b = Λ 0
  levQ : ∀ b, L.levQ 0 b = LevQFam.top X.E X.K (R.N 0) (QE sel (mu : Chr X.F X.E X.K))
theorem mem_grp_of_eq {E K : Type} [Field E] [NumberField E] [Field K] {n : ℕ} {SG : Finset (HeightOneSpectrum (𝓞 E))} {Λ₁ Λ₂ : LevFam E K n SG}
    (h : Λ₁ = Λ₂) {g : GLG E n SG} (hg : g ∈ Λ₁.grp) : g ∈ Λ₂.grp := h ▸ hg
def levelZeroClassMap (c : (chFY W sel mu cst L u m2 0).Cl) : StCl W Λ u 0 := (stepGSD W Λ u 0).cls (classRepresentativePair c).deco
def stabZeroY (H : Step0Hyp Λ L) {b : L.β 0} (x : PtY W cst L u m2 0 b) :
    MulAction.stabilizer ((chFY W sel mu cst L u m2 0).mem b).G x → MulAction.stabilizer (stepGSD W Λ u 0).G x.deco :=
  fun g => ⟨(g.1.1, ⟨g.1.2.1.1, mem_grp_of_eq (H.levG b) g.1.2.1.2⟩), congrArg PtY.deco g.2⟩
variable (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x))
variable (W Λ cst L u m2) in

def e0LY : (StCl W Λ u 0 → FrS X σ₀ (R.N 0) → ℂ) →ₗ[ℂ] ((chFY W sel mu cst L u m2 0).Cl → FrS X σ₀ (R.N 0) → ℂ) where
  toFun F c := (stepEv W Λ σ₀ hσ u 0).atPt (classRepresentativePair c).deco F
  map_add' F G := by
    funext c
    exact map_add ((stepEv W Λ σ₀ hσ u 0).trPt (classRepresentativePair c).deco) _ _
  map_smul' t F := by
    funext c
    exact map_smul ((stepEv W Λ σ₀ hσ u 0).trPt (classRepresentativePair c).deco) t _
end Zero
end Formalism.L2.Col


