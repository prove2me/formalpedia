-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.Surj.conv_tmul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:52:29.276792+00:00
-- url     : https://prove2.me/submissions/0b738e35-06d1-43a3-944a-75a3784d8418

import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_7e.hex_3b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountSurj
import Definitions.hex_b5.hex_32.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountWaLat
import Definitions.hex_c5.hex_de.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountConv
import Theorems.hex_28.hex_bf.Thm_Formalism_MainNotions_Gaps_CC_Surj_conv_tmul_smul
import Theorems.hex_4d.hex_96.Thm_Formalism_MainNotions_Gaps_CC_Surj_conv_one_tmul_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.Surj
open Formalism.UG Formalism.UG.CS Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
local notation "ιA" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
local notation "Sv[" v "]" => tensInt (F := F) (adicCompletion F v) (intOE E)
  (ValuationSubring.toSubring (adicCompletionIntegers F v))
local notation "ιv[" v "]" => inclE (F := F) (E := E) (adicCompletion F v)
namespace Formalism.MainNotions.Gaps.CC.Surj
theorem _root_.solution (Λ : Submodule (𝓞 E) (n → E)) (y : n → E) (a : F) {c : 𝔸}
    (hc : c ∈ intAd F) (hy : (algebraMap F E a) • y ∈ Λ) :
    (fun i => y i ⊗ₜ[F] (a • c)) ∈ latS (F := F) 𝔸 𝒮 Λ := by
  have : (fun i => y i ⊗ₜ[F] (a • c)) =
      (⟨_, conv_one_tmul_mem (E := E) hc⟩ : 𝒮) • (fun i => ιA (((algebraMap F E a) • y) i)) := by
    funext i
    rw [conv_tmul_smul]
    rfl
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hy, rfl⟩)
end Formalism.MainNotions.Gaps.CC.Surj
