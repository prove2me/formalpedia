-- Prove2me | Definitions.hex_c9.hex_4b.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_LocPackC
-- name    : Formalism_LocalToGlobal_GroupLattices_TiedFamilies_LocPackC
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T06:27:25.421529+00:00
-- url     : https://prove2.me/theorems/c94b9a72-e007-5ab7-bfdb-cef1222d9fe1
-- title:
--   Loc Pack C
-- statement:
--   Definitions and structural lemmas for Loc Pack C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/TiedFamilies/LocPackC.lean

import Definitions.hex_43.hex_99.Def_Formalism_LocalToGlobal_GroupLattices_StdSubAtOfRing
import Definitions.hex_2c.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_FillInstRecEqWj
import Definitions.hex_20.hex_5e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatTies
import Theorems.hex_00.hex_e5.Thm_Formalism_L2_G_settingStd
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G NumberField
namespace Formalism.L2.G
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.BasicNotions.factResChar
abbrev nFr (D : D7) (p : ℕ) : ℕ := orderOf (zH D.R.toFrame (hP D p))
section Pack
variable (D : D7) (u : D.what₂.Word)
  (Lc : ColLevel D.R D.host.F D.host.E D.sp D.host.g (D.mem u).C (D.mem u).A (D.clsLat u)) (w : D.what₂.places.Pl)
  (h5 : 5 ≤ D.what₂.places.resChar w) (h2 : 2 ≤ nFr D (D.what₂.places.resChar w))
  (he : Even (nFr D (D.what₂.places.resChar w)))
  (I : LocId Lc (D.what₂.places.resChar w) (nOrb (zH D.R.toFrame (hP D (D.what₂.places.resChar w))))
    (WQ (D.what₂.places.resChar w) (nFr D (D.what₂.places.resChar w)))
    (QQ (D.what₂.places.resChar w) (nFr D (D.what₂.places.resChar w))))
  (ψ : Formalism.L2.Herm.awayFrom₂ Lc (D.what₂.places.resChar w) →* (ORec D w (nFr D (D.what₂.places.resChar w)))ˣ)
def locPackC : LocPack D u Lc (D.what₂.places.resChar w) where
  W := WQ (D.what₂.places.resChar w) (nFr D (D.what₂.places.resChar w))
  Qq := QQ (D.what₂.places.resChar w) (nFr D (D.what₂.places.resChar w))
  O := ORec D w (nFr D (D.what₂.places.resChar w))
  Kf := KfRec D w (nFr D (D.what₂.places.resChar w))
  ι := (extRec D w (nFr D (D.what₂.places.resChar w))).φK.comp
    (iota (D.what₂.places.resChar w) (nFr D (D.what₂.places.resChar w)))
  σ := sig (D.what₂.places.resChar w) (nFr D (D.what₂.places.resChar w))
  j := (extRec D w (nFr D (D.what₂.places.resChar w))).φ.comp
    (jO (D.what₂.places.resChar w) (nFr D (D.what₂.places.resChar w)))
  w := (extRec D w (nFr D (D.what₂.places.resChar w))).φ (wU (D.what₂.places.resChar w) (nFr D (D.what₂.places.resChar w)))
  hS := setting_ext (settingStd (D.what₂.places.resChar w) (nFr D (D.what₂.places.resChar w)) h5 h2 he)
    (extRec D w (nFr D (D.what₂.places.resChar w)))
  I := I
  ψ := ψ
end Pack
end Formalism.L2.G


