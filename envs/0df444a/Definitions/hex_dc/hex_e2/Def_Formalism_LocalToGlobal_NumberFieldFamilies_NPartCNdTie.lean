-- Prove2me | Definitions.hex_dc.hex_e2.Def_Formalism_LocalToGlobal_NumberFieldFamilies_NPartCNdTie
-- name    : Formalism_LocalToGlobal_NumberFieldFamilies_NPartCNdTie
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T07:57:23.978923+00:00
-- url     : https://prove2.me/theorems/dce227f7-6489-5e3a-b5a3-52145147306a
-- title:
--   NPart CNd Tie
-- statement:
--   Definitions and structural lemmas for NPart CNd Tie, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/NPartCNdTie.lean

import Definitions.hex_51.hex_fe.Def_Formalism_LocalToGlobal_NumberFieldFamilies_GamCSpec
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Module Module.End Formalism.ConjugateSelfDual ReciprocityTheory.Gal
namespace Formalism.L2.Fam.NPC
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
section Gen
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (B : LocBase0 H what₂)
def bjC (hI : OsInt B) (i : LocT B) (g : (what₂.MjLat (jOf B i)).gen) : BjC B hI i :=
  (bjRel B hI i).mkQ (Pi.basisFun (OOf B i) _ g)
def idealAt {j : ℕ} {w : what₂.places.Pl} (p : ℕ × what₂.places.Pl) (hp : p = (j, w))
    (I : Ideal (heckeAlg0 B p.1 p.2)) : Ideal (heckeAlg0 B j w) := by
  subst hp; exact I
def mxC (j : ℕ) (w : what₂.places.Pl) (i : LocT B) : Ideal (heckeAlg0 B j w) := by
  classical
  exact if h : i.1 = (j, w) then idealAt B i.1 h i.2.1 else ⊥
def PsiC (hC : PartCompl B) (hL : MtLoc B hC) (i : LocT B) :
    TensorProduct (OOf B i) (FractionRing (OOf B i)) (MtSub B hC i) →ₗ[FractionRing (OOf B i)] B.V (jOf B i) (wOf B i) :=
  (partOf B i).subtype.comp (mtEquiv B hC hL i).toLinearMap
end Gen
end Formalism.L2.Fam.NPC


