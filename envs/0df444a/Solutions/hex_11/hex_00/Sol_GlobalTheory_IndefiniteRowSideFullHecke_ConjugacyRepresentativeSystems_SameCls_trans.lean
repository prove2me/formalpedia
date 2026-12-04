-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.ConjugacyRepresentativeSystems.SameCls.trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:58:42.622155+00:00
-- url     : https://prove2.me/submissions/82b1396e-8316-404a-ad13-bc1afbe9cc2b

import Mathlib
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_99.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ConjugacyRepresentativeSystems

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ConjugacyRepresentativeSystems
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace GlobalTheory.IndefiniteRowSideFullHecke.ConjugacyRepresentativeSystems
namespace SameCls
theorem _root_.solution {d d' d'' : DecoSet E n ST SG} (h : SameCls d d') (h' : SameCls d' d'') :
    SameCls d d'' := by
  obtain ⟨γ, k, hk, rfl⟩ := h
  obtain ⟨γ', k', hk', rfl⟩ := h'
  exact ⟨γ' * γ, k' * k, mul_mem hk' hk,
    mul_smul ((γ', k') : UF E n × GLG E n SG) ((γ, k) : UF E n × GLG E n SG) d⟩
end SameCls
end GlobalTheory.IndefiniteRowSideFullHecke.ConjugacyRepresentativeSystems
