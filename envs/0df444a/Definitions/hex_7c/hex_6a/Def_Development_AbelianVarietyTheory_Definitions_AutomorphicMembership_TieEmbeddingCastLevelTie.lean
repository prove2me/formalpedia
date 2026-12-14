-- Prove2me | Definitions.hex_7c.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TieEmbeddingCastLevelTie
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TieEmbeddingCastLevelTie
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T06:03:53.629674+00:00
-- url     : https://prove2.me/theorems/7c6a852e-b825-5019-8105-946727975265
-- title:
--   Tie Embedding Cast Level Tie
-- statement:
--   Definitions and structural lemmas for Tie Embedding Cast Level Tie, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/TieEmbeddingCastLevelTie.lean

import Mathlib
import Definitions.hex_bf.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FrobOrderSpec
import Definitions.hex_9d.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_TiedRec
import Definitions.hex_c6.hex_23.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieIwLevTieOf
import Definitions.hex_ca.hex_9e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_CmpHyp0P
import Definitions.hex_ac.hex_2b.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_SelfDualAtColLevel
import Definitions.hex_9e.hex_81.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_GTiedFOfIsRecCEv
import Definitions.hex_13.hex_16.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_RecThm
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_4a.hex_84.Thm_Formalism_L2_G_fullTiedC_base
import Theorems.hex_7f.hex_77.Thm_Formalism_L2_G_gatIs_recG
import Theorems.hex_ce.hex_fd.Thm_Formalism_L2_G_isHyperbolicAt_rec_of_placeIdentification
import Theorems.hex_06.hex_38.Thm_Formalism_L2_G_locAt_iw_C
import Theorems.hex_25.hex_a6.Thm_Formalism_L2_G_pos_C
import Theorems.hex_30.hex_0c.Thm_Formalism_L2_G_stdSubAt_of_ring
import Theorems.hex_a1.hex_79.Thm_Formalism_L2_G_tieIw_levTieOf
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G NumberField IsDedekindDomain Formalism.UG Formalism.L2.Forms
namespace GlobalTheory.Mem.LocalPack
attribute [local instance] Formalism.BasicNotions.factResChar Formalism.BasicNotions.Host.cmStar
section Ext
abbrev extMap := @Formalism.L2.G.ExtOf.map
variable {Os Ks O Kf O' Kf' : Type} [CommRing Os] [Field Ks] [Algebra Os Ks] [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf] [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Field Kf']
  [Algebra O' Kf']
end Ext
section Ties
abbrev RingTie := @Formalism.L2.G.RingCompatibleAt
abbrev LocalIs := @Formalism.L2.G.GatIs
abbrev AllTies := @Formalism.L2.G.GroupCompatibilityAll
abbrev castLevelTie := @Formalism.L2.G.levTieOf
abbrev tieEmbedding := @Formalism.L2.G.tieIw
abbrev hermTies := @Formalism.L2.G.hermitianLevelZeroOfRecursion
abbrev comparisonData := @Formalism.L2.G.cmpInC
abbrev recordAllTies := @Formalism.L2.G.groupCompatibilityOfRecursion
alias standardSub_of_ringTie := Formalism.L2.G.stdSubAt_of_ring
alias localIs_of_hyperspecial := Formalism.L2.G.gatIs_recG
alias castLevelTie_basis := Formalism.L2.G.levTieOf_fr
alias castLevelTie_splitting := Formalism.L2.G.levTieOf_spl
alias tieEmbedding_castLevelTie := Formalism.L2.G.tieIw_levTieOf
alias ringTie_record := Formalism.L2.G.ringTied_recC
alias hermTies_level := Formalism.L2.G.fullTiedC_base
alias localIs_record := Formalism.L2.G.gatIs_recC
alias hermTies_basis_rational := Formalism.L2.G.frRat_C
alias comparison_embedding_eq := Formalism.L2.G.locAt_iw_C
alias comparison_positions := Formalism.L2.G.pos_C
end Ties
section Bridge
end Bridge
section Record
variable (D : D7) (sc : Scale) (Ce : ℝ)
  (Lc : ∀ u, ColLevel D.R D.host.F D.host.E D.sp D.host.g (D.mem u).C (D.mem u).A (D.clsLat u))
  (I : ∀ u (w : D.what₂.places.Pl), GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w) →
    LocId (Lc u) (D.what₂.places.resChar w) (nOrb (zH D.R.toFrame (hP D (D.what₂.places.resChar w))))
      (WQ (D.what₂.places.resChar w) (nFr D (D.what₂.places.resChar w)))
      (QQ (D.what₂.places.resChar w) (nFr D (D.what₂.places.resChar w))))
  (ψ : ∀ u (w : D.what₂.places.Pl), GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w) →
    Formalism.L2.Herm.awayFrom₂ (Lc u) (D.what₂.places.resChar w) →* (ORec D w (nFr D (D.what₂.places.resChar w)))ˣ)
  (hd : ∀ u w h, ((packC D Lc I ψ u w h).gat (rSc sc D.R.k (D.what₂.places.resChar w))
    (epSc D.R sc Ce (D.what₂.places.resChar w))).d = Module.finrank ℂ (D.mem u).A.Mu0)
example : Joints.StdSubAt (recC D sc Ce Lc I ψ hd) :=
  standardSub_of_ringTie _ (ringTie_record D sc Ce Lc I ψ hd)
example (u : D.what₂.Word) (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) :
    LocalIs (recC D sc Ce Lc I ψ hd) Lc u w hg :=
  localIs_of_hyperspecial D sc Ce Lc (packC D Lc I ψ) hd Lc (fun _ => rfl)
    (fun u w h => isHyperbolicAt_rec_of_placeIdentification D u w h (I u w h)) u w hg
end Record
abbrev IsConcrete := @Formalism.L2.G.IsRecC
alias IsConcrete.intro := Formalism.L2.G.IsRecC.intro
example {D : D7} {u : D.what₂.Word} {w : D.what₂.places.Pl} {hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)}
    {v : Fin (D.gat u w hg).P.nV} (h : RingTie D u w hg v) :
    Nonempty (WQ (D.what₂.places.resChar w) ((D.gat u w hg).P.n' v) ≃+* (D.gat u w hg).P.W v) :=
  h.elim fun e _ => ⟨e⟩
example {D : D7} {Gt : GatTies D} {c : LatCmp D} : IsConcrete D Gt c ↔ IsRecC D Gt c := Iff.rfl
end GlobalTheory.Mem.LocalPack


