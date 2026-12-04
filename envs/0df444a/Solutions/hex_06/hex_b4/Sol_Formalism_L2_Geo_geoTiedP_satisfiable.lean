-- Prove2me | solution 1 for Formalism.L2.Geo.geoTiedP_satisfiable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T19:48:21.135025+00:00
-- url     : https://prove2.me/submissions/c2c89355-8f79-4b39-8983-873e01fc974c

import Definitions.hex_e9.hex_94.Def_Formalism_LocalToGlobal_LatticeGeometry_GeoTiedN
import Definitions.hex_ac.hex_00.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_ClsSum
import Definitions.hex_04.hex_c4.Def_Formalism_LocalToGlobal_LatticeGeometry_GeoTiedP
import Theorems.hex_ef.hex_21.Thm_Formalism_L2_Geo_isoInv_famFlJ
import Theorems.hex_c7.hex_10.Thm_Formalism_L2_Geo_levInTie_famFlJ
import Theorems.hex_cc.hex_df.Thm_Formalism_L2_Geo_tiedX_fl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Geo
variable {D : D7} {G : DV.Geo D.what₂.LL} {Lev : Type}
variable (D)
namespace Formalism.L2.Geo
theorem _root_.solution (X0 : DivX D) (KO : Type) [Field KO] [NumberField KO] (eO : 𝓞 KO ≃+* D.what₂.O)
    (kL : KO →+* D.what₂.LL) (kL_eO : ∀ x : 𝓞 KO, kL (x : KO) = D.what₂.OtoLL (eO x))
    (jc : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)) (hjc : ComplexEmbeddingsCompatible jc) :
    ∃ X : DivX D, GeoTiedP X (fun _ _ => True) :=
  ⟨divXFl D jc X0, famFlJ D jc KO eO kL kL_eO, fun p _ => Equiv.refl _, fun _ _ _ => Equiv.refl _,
    tiedX_fl D jc X0, hjc, fun _ _ _ _ _ => trivial, isoInv_famFlJ D jc KO eO kL kL_eO,
    levInTie_famFlJ D jc KO eO kL kL_eO⟩
end Formalism.L2.Geo
