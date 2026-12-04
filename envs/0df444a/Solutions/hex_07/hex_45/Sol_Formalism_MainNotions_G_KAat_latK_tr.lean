-- Prove2me | solution 1 for Formalism.MainNotions.G.KAat.latK_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:29:11.418292+00:00
-- url     : https://prove2.me/submissions/f891367a-78de-46ec-86f6-bb0967dafd48

import Definitions.hex_1e.hex_6b.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_PtStep0
import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
import Definitions.hex_3e.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ToLEInvApply
import Theorems.hex_fc.hex_89.Thm_Formalism_MainNotions_G_KAat_latAd_rat
import Theorems.hex_b9.hex_62.Thm_Formalism_MainNotions_G_KAat_latAd_stab
import Theorems.hex_4f.hex_65.Thm_Formalism_MainNotions_G_KAat_compan_mvL
import Theorems.hex_34.hex_db.Thm_Formalism_MainNotions_G_KAat_toStd_mvL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.PairingIndexBounds.F
open scoped TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.KAat
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {N : ℕ}
namespace Formalism.MainNotions.G.KAat
theorem _root_.solution (J : Matrix (Fin N) (Fin N) E) (a : 𝓞 E) (y κ₀ : GL (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F))
    (Lb : Submodule (𝓞 E) (Fin N → E)) (γ₀ : GL (Fin N) E) (hγ : γ₀ ∈ UJ (sp.cm.sig : E →+* E) J) (hκ : HatStab Lb κ₀) :
    latK sp J a (bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ₀ * y * κ₀) Lb = (latK sp J a y Lb).map
      (((stdG (sp.cm.sig : E →+* E) J γ₀ : (Fin N → E) ≃ₗ[E] (Fin N → E)) : (Fin N → E) →ₗ[E] (Fin N → E)).restrictScalars (𝓞 E)) := by
  unfold latK
  rw [latAd_stab _ _ _ hκ, latAd_rat, compan_mvL J a γ₀ hγ, toStd_mvL]
end Formalism.MainNotions.G.KAat
