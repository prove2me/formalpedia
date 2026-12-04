-- Prove2me | Definitions.hex_b5.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyLocalToGlobalRingMapIndEtale
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyLocalToGlobalRingMapIndEtale
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T15:17:00.56383+00:00
-- url     : https://prove2.me/theorems/b5741ce4-25fb-5fa2-8fd6-b8550f37504b
-- title:
--   Etale Cohomology Local To Global Ring Map Ind Etale
-- statement:
--   Definitions and structural lemmas for Etale Cohomology Local To Global Ring Map Ind Etale, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCohomologyLocalToGlobalRingMapIndEtale.lean

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_45.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleEquivalenceSchemeOfStrictlyHenselianStalksStatement
import Definitions.hex_db.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyEquivalenceBasicPropertiesStatement
import Definitions.hex_ac.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIndEtaleAlgebraOfStrictlyHenselianEtaleStalkAfStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
namespace GlobalTheory.LocGlobRing
noncomputable def pbIso (A X O : Type) [CommRing A] [CommRing X] [CommRing O] [Algebra A X] [Algebra A O]
    (g : Spec (CommRingCat.of X) ⟶ Spec (CommRingCat.of A)) (hg : g = Spec.map (CommRingCat.ofHom (algebraMap A X))) :
    pullback g (Spec.map (CommRingCat.ofHom (algebraMap A O))) ≅ Spec (CommRingCat.of (O ⊗[A] X)) :=
  pullback.congrHom hg rfl ≪≫ pullbackSymmetry _ _ ≪≫ pullbackSpecIso A O X
end GlobalTheory.LocGlobRing
namespace GlobalTheory.LocGlobRing
end GlobalTheory.LocGlobRing


