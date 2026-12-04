-- Prove2me | Definitions.hex_2c.hex_17.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_RecursiveTieLevelZeroEq
-- name    : Formalism_LocalToGlobal_GroupLattices_TiedFamilies_RecursiveTieLevelZeroEq
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T10:54:59.275996+00:00
-- url     : https://prove2.me/theorems/2c17c756-9a09-55f0-a922-65b7ec3cb888
-- title:
--   Recursive Tie Level Zero Eq
-- statement:
--   Definitions and structural lemmas for Recursive Tie Level Zero Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/TiedFamilies/RecursiveTieLevelZeroEq.lean

import Definitions.hex_f7.hex_31.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieTrJ
import Definitions.hex_c1.hex_39.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_FullTiedCBase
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
open Formalism.BasicNotions Formalism.MainNotions.G NumberField IsDedekindDomain
namespace Formalism.L2.G
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.Herm Formalism.L2.Forms Formalism.UG Formalism.MainNotions
attribute [local instance] Formalism.BasicNotions.factResChar
section Joints
variable (D : D7)
  (g' : ∀ u (w : D.what₂.places.Pl), GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w) → GAtP (D.what₂.places.resChar w))
  (hd' : ∀ u w h, (g' u w h).d = Module.finrank ℂ (D.mem u).A.Mu0)
end Joints
variable (D : D7) (sc : Scale) (Ce : ℝ)
  (Lc : ∀ u, ColLevel D.R D.host.F D.host.E D.sp D.host.g (D.mem u).C (D.mem u).A (D.clsLat u))
section RecG
variable (X : ∀ u (w : D.what₂.places.Pl), GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w) →
    LocPack D u (Lc u) (D.what₂.places.resChar w))
  (hd : ∀ u w h, ((X u w h).gat (rSc sc D.R.k (D.what₂.places.resChar w)) (epSc D.R sc Ce (D.what₂.places.resChar w))).d =
    Module.finrank ℂ (D.mem u).A.Mu0)
def noG_recG (H : FullTiedNoG D) : FullTiedNoG (recG D sc Ce Lc X hd) := fullSet D _ hd H
def hermitianFormsOfRecursiveGroup (H : FullTiedNoG D) (hL : ∀ u, H.base.lev0 u = Lc u) : FullTied (recG D sc Ce Lc X hd) :=
  (noG_recG D sc Ce Lc X hd H).toFull fun u w hg => levTieOf (hL u) (levTieG D sc Ce Lc X hd u w hg)
def formsOfRecursiveGroup {u : D.what₂.Word} (T : Forms0 D u) : Forms0 (recG D sc Ce Lc X hd) u := forms0Set D _ hd T
end RecG
end Formalism.L2.G


