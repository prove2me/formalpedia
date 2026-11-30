-- Prove2me | Definitions.hex_f7.hex_31.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieTrJ
-- name    : Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieTrJ
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T17:11:14.938437+00:00
-- url     : https://prove2.me/theorems/f731ba31-af36-417a-8b89-2a5995b74f7b
-- title:
--   Tie Tr J
-- statement:
--   Definitions and structural lemmas for Tie Tr J, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/TiedFamilies/TieTrJ.lean

import Definitions.hex_93.hex_ec.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieTrF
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
open Formalism.L2.Herm Formalism.L2.Forms
variable (D : D7)
  (g' : ∀ u (w : D.what₂.places.Pl), GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w) → GAtP (D.what₂.places.resChar w))
  (hd' : ∀ u w h, (g' u w h).d = Module.finrank ℂ (D.mem u).A.Mu0)
def FullTiedNoG.cols {D : D7} (X : FullTiedNoG D) : ColsHerm D where
  base := X.base.toHermCols
  atT := X.atT
  levelZeroCompatibility := X.levelZeroCompatibility
  ad := X.ad
  cof := X.cof
  piG := X.piG
  stabMap := X.stabMap
  fvI := X.fvI
  std := X.std
  baseL := X.baseL
set_option maxHeartbeats 4000000 in

def colsHermSet (C : ColsHerm D) : ColsHerm (setGat D g' hd') where
  base := colsSet D g' hd' C.base
  atT := fun u => atTSet D g' hd' (C.atT u)
  levelZeroCompatibility := C.levelZeroCompatibility
  ad := adSet D g' hd' _ _ C.ad
  cof := C.cof
  piG := C.piG
  stabMap := C.stabMap
  fvI := C.fvI
  std := C.std
  baseL := C.baseL
set_option maxHeartbeats 8000000 in
theorem jointSet' (C : ColsHerm D) {u : D.what₂.Word} (T : FormsTied D u) (h : Joint C u T) :
    Joint (colsHermSet D g' hd' C) u (formsSet D g' hd' T) := { h with }
set_option maxHeartbeats 8000000 in

def columnsWithReplacedGroup (C : ColsTied D) : ColsTied (setGat D g' hd') where
  herm := colsHermSet D g' hd' C.herm
  forms := fun u => formsSet D g' hd' (C.forms u)
  joint := fun u => jointSet' D g' hd' C.herm (C.forms u) (C.joint u)
  gl_const := C.gl_const
  chi := C.chi
  fr_const := C.fr_const
  frP_const := C.frP_const
end Formalism.L2.G


