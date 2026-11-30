-- Prove2me | solution 1 for GlobalTheory.NormSum.AdLattice.int_of_lat_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:06:14.320485+00:00
-- url     : https://prove2.me/submissions/94174f05-06c0-4b31-8f38-ce4a5f1388c0

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_6a.hex_2c.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEasy
import Definitions.hex_5e.hex_1a.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_LevelSubgroupFiniteAdelicStandard
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Theorems.hex_1c.hex_da.Thm_GlobalTheory_NormSum_AdLattice_lat_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.AdLattice
open Matrix TensorProduct NumberField IsDedekindDomain Formalism.UG Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
local notation "ι" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
namespace GlobalTheory.NormSum.AdLattice
theorem _root_.solution {g g' : GL n 𝒜} (h : lat g ≤ lat g') (i j : n) :
    ((g'⁻¹ * g : GL n 𝒜) : Matrix n n 𝒜) i j ∈ 𝒮 := by
  have h1 := (lat_span g ((g : Matrix n n 𝒜) *ᵥ Pi.single j 1)).2 (by
    intro k
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec, Pi.single_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _)
  have h2 := (lat_span g' _).1 (Submodule.span_mono (Set.image_mono h) h1) i
  rwa [mulVec_mulVec, ← Units.val_mul, mulVec_single_one] at h2
end GlobalTheory.NormSum.AdLattice
