-- Prove2me | Definitions.hex_42.hex_2c.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_CocycleComponentRelation
-- name    : Formalism_FrobeniusContraction_FrobeniusContractionProofs_CocycleComponentRelation
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T12:47:43.894677+00:00
-- url     : https://prove2.me/theorems/422ca593-2764-544b-8c2a-22f247397f3b
-- title:
--   Cocycle Component Relation
-- statement:
--   Definitions and structural lemmas for Cocycle Component Relation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/CocycleComponentRelation.lean

import Definitions.hex_22.hex_df.Def_Formalism_FrobeniusContraction_Statement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.WachCohomologyFacts.PExt
open Formalism.WachCohomologyFacts
variable {O A AA : Type} [CommRing O] [CommRing A] [Algebra O A] [CommRing AA] [Algebra O AA]
  [Algebra A AA] [IsScalarTower O A AA]
variable {V : Type} [AddCommGroup V] [Module AA V] [Module A V] [IsScalarTower A AA V]
  [Module O V] [IsScalarTower O AA V]
def extMap (f : V →ₗ[O] V) (g : AA →ₐ[O] AA) (w : V) : V × AA →ₗ[O] V × AA where
  toFun p := (f p.1 + g p.2 • w, g p.2)
  map_add' p p' := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul, Prod.mk_add_mk, Prod.mk.injEq,
      and_true]
    abel
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, Prod.smul_mk, smul_add,
      smul_assoc]
section
variable {B : Base O A} {E : Amb B AA} {n : ℕ} (W : WachDatum E n V)
def NN (i : ZMod n) : Submodule A (V × AA) := (W.N i).prod (1 : Submodule A AA)
variable {W}
end
end Formalism.WachCohomologyFacts.PExt


