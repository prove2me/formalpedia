-- Prove2me | Definitions.hex_5b.hex_f5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_LocFinE
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_LocFinE
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T15:46:47.639886+00:00
-- url     : https://prove2.me/theorems/5bf5262a-7936-5cdb-9099-c025f3b5786f
-- title:
--   Loc Fin E
-- statement:
--   Definitions and structural lemmas for Loc Fin E, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitarySchrodingerModel/LocFinE.lean

import Definitions.hex_dc.hex_5d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_NDDefs
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.PfSWUS.Loc
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont
open scoped TensorProduct
def LocFinE : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
  ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → ∀ n : ℕ, n < M →
  ∀ (d : ℕ) (bs : Module.Basis (Fin d) F E) (ψ : AddChar (AF F) ℂ), HeckeCharacterZeroLocus.SiegelWeilU.IsCharAF F ψ →
  ∀ (v : HeightOneSpectrum (𝓞 F)),
    (∀ x : Fv F v ⊗[F] E, IsIntegral (v.adicCompletionIntegers F) x ↔
      ∀ k, (Algebra.TensorProduct.basis (Fv F v) bs).repr x k ∈ v.adicCompletionIntegers F) →
  ∀ (μv : Measure (Fin n → Fin M → Fv F v ⊗[F] E)) (νv : Measure (HermR (Fv F v) σ n))
    (lam : Measure (Fin n → Fv F v ⊗[F] E)),
    SdW F E σ M J (Fv F v) (psiV F ψ v) n μv → SdHerm F E σ (Fv F v) (psiV F ψ v) n νv → lam.IsAddHaarMeasure →
  ∀ (Φv : (Fin n → Fin M → Fv F v ⊗[F] E) → ℂ), IsSB Φv →
  ∀ g : HermR (Fv F v) σ n → ℂ,
    IsContDensityOn μv (gramR (Fv F v) σ J) Subtype.val νv
      {S | IsUnit (S : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)).det} Φv g →
  ∀ T : HermR (Fv F v) σ n, IsUnit (T : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)).det →
    ∃ W : ℂ → ℂ, AnalyticOnNhd ℂ W Set.univ ∧
      (∀ z : ℂ, (n : ℝ) / 2 < z.re → W z = ∫ b, ((nuV bs v lam σ b : ℝ) : ℂ) ^ (-(z - ((M : ℂ) - n) / 2)) *
        jtR (Fv F v) σ J (psiV F ψ v) μv Φv b *
        psiV F ψ v (-trPair (Fv F v) (T : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) b) ∂νv) ∧
      W (((M : ℂ) - n) / 2) = g T
end PositivityTheory.PfSWUS.Loc
end


