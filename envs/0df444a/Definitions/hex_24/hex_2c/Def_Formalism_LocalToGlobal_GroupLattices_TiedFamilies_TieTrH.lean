-- Prove2me | Definitions.hex_24.hex_2c.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieTrH
-- name    : Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieTrH
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T16:20:22.71209+00:00
-- url     : https://prove2.me/theorems/242c9737-20b0-411f-9c9a-e957990d9075
-- title:
--   Tie Tr H
-- statement:
--   Definitions and structural lemmas for Tie Tr H, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/TiedFamilies/TieTrH.lean

import Definitions.hex_f1.hex_3c.Def_Formalism_LocalToGlobal_HermitianColumns_ColsHerm
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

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
variable (D : D7)
  (g' : ∀ u (w : D.what₂.places.Pl), GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w) → GAtP (D.what₂.places.resChar w))
  (hd' : ∀ u w h, (g' u w h).d = Module.finrank ℂ (D.mem u).A.Mu0)
abbrev setGat : D7 := { D with gat := g', gat_d := hd' }
open Formalism.L2.Herm
structure FullTiedNoG (D : D7) extends AllTied D where
  levelZeroCompatibility : Lev0Tied D base.toHermCols atT
  ad : AdTied D base.toHermCols atT
  cof : CofTied D base.toHermCols atT
  piG : PiGConst D base.toHermCols atT levelZeroCompatibility
  stabMap : StabMapTied D base.toHermCols atT
  fvI : FvStepTied D base.toHermCols atT
  relDet : RelativeDeterminantCompatible D base
  std : StdTied D
  vpos : PositiveVolumeCompatible D
  baseL : BaseTied D base.toHermCols atT
def FullTiedNoG.ofFull {D : D7} (X : FullTied D) : FullTiedNoG D := { X with }
def FullTiedNoG.toFull {D : D7} (X : FullTiedNoG D) (g : GTied D X.base) : FullTied D := { X with g := g }
def colsSet (H : HermCols D) : HermCols (setGat D g' hd') := { H with }
def hermSet (H : HermTied D) : HermTied (setGat D g' hd') := { H with }
set_option maxHeartbeats 4000000 in

def atTSet {u : D.what₂.Word}
    {e : (D.mem u).A.vT ≃ {v : HeightOneSpectrum (𝓞 D.host.F) // (((D.mem u).A.T : ℕ) : 𝓞 D.host.F) ∈ v.asIdeal}}
    {eF : ∀ v : (D.mem u).A.vT, (D.mem u).A.Fv v ≃+* (𝓞 D.host.F ⧸ (e v).1.asIdeal)} (A : AtT D u e eF) :
    AtT (setGat D g' hd') u e eF := { A with }
set_option maxHeartbeats 4000000 in
def allSet (H : AllTied D) : AllTied (setGat D g' hd') where
  base := hermSet D g' hd' H.base
  atT := fun u => atTSet D g' hd' (H.atT u)
  vol := H.vol
set_option maxHeartbeats 4000000 in
theorem adSet (H : HermCols D) (aT : ∀ u, AtT D u (H.vT u) (H.Fv u)) (h : AdTied D H aT) :
    AdTied (setGat D g' hd') (colsSet D g' hd' H) (fun u => atTSet D g' hd' (aT u)) :=
  { h with }
set_option maxHeartbeats 4000000 in

def fullSet (H : FullTiedNoG D) : FullTiedNoG (setGat D g' hd') where
  toAllTied := allSet D g' hd' H.toAllTied
  levelZeroCompatibility := H.levelZeroCompatibility
  ad := adSet D g' hd' _ _ H.ad
  cof := H.cof
  piG := H.piG
  stabMap := H.stabMap
  fvI := H.fvI
  relDet := H.relDet
  std := H.std
  vpos := H.vpos
  baseL := H.baseL
end Formalism.L2.G


