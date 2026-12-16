-- Prove2me | Definitions.hex_6e.hex_98.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EmbeddingCompatHeq
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EmbeddingCompatHeq
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T16:30:10.272485+00:00
-- url     : https://prove2.me/theorems/6e98f255-e84e-5aeb-8bab-3d133f4b4bad
-- title:
--   Embedding Compat Heq
-- statement:
--   Definitions and structural lemmas for Embedding Compat Heq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EmbeddingCompatHeq.lean

import Mathlib
import Definitions.hex_61.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormsOver
import Definitions.hex_a2.hex_60.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotRedDouble
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_3c.hex_4b.Def_Formalism_LocalToGlobal_LatticeGeometry_Inhabited
import Definitions.hex_a3.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsKeySectionUnifStatement
import Definitions.hex_f1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsSmulOfPreservesFrameOrbits
import Theorems.hex_7f.hex_e1.Thm_GlobalTheory_ShFam_SrcFam_pins

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.TrueGeo
namespace GlobalTheory.ShFam.AsmCheck
variable {D : D7} {A : Amb D}
section One
variable {N j : ℕ} {S : Sig A N j} {κ : Lv A} (s : FinalTheorems S κ) (L : CmList A) (C : CxSt D.what₂.LL)
end One
section Comparison₂
variable {T : Top D} {h : LawsP T} {F : SrcFam (ambOf T.Q h.pins.1)} {t : ParTie T.Q h.pins.1 F}
  {L : CmList (ambOf T.Q h.pins.1)} {C : CxSt D.what₂.LL} {K : CutSt C} {R : ResSt C}
  {jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)} {ng : NgPkg} {k : Kits F L C jC ng}
end Comparison₂
section More
variable {T : Top D} {h : LawsP T} {F : SrcFam (ambOf T.Q h.pins.1)}
  {L : CmList (ambOf T.Q h.pins.1)} {C : CxSt D.what₂.LL} {K : CutSt C} {R : ResSt C}
  {jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)} {ng : NgPkg} {k : Kits F L C jC ng}
end More
section FromFlags
def padAny (N j : ℕ) (hj : j ≤ N) (Comp : Type) (jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)) :
    PadPkg D N j Comp jC ngJunk :=
  { padJunk D N j hj jC with
    Pt := Empty
    compPt := fun y => y.elim
    phiDR := fun _ y => y.elim
    phiMod := fun _ y => y.elim
    phiFr := fun _ y => y.elim
    phiFr_unram := fun _ y => y.elim
    normDetT := fun _ _ y => y.elim
    normDetH := fun _ _ y => y.elim
    htDetT := fun _ _ _ => 0 }
end FromFlags
end GlobalTheory.ShFam.AsmCheck


