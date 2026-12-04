-- Prove2me | Definitions.hex_b8.hex_b6.Def_Development_WeilBound_CoreStatements_SatakeConjugation_CsdDefs
-- name    : Development_WeilBound_CoreStatements_SatakeConjugation_CsdDefs
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T21:43:23.715095+00:00
-- url     : https://prove2.me/theorems/b8b6ac48-f2fd-58b0-a5ff-112fb374968a
-- title:
--   Csd Defs
-- statement:
--   Definitions and structural lemmas for Csd Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SatakeConjugation/CsdDefs.lean

import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_c5.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSatakeOfIsLocComp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
namespace PositivityTheory.NCmp
open GlobalTheory.CuspRep
def SatFlip : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (a : ℕ) (π π' : CuspSub L a) (T : π.V ≃ₗ[ℂ] π'.V),
    (∀ o φ, T (π.op (thetaOp o) φ) = π'.op o (T φ)) →
    ∀ (w : HeightOneSpectrum (𝓞 L)) (B : Multiset ℂˣ), (CG.mk π).HasSat w B →
      (CG.mk π').HasSat (conjSrc (IsCMField.complexConj L).toRingEquiv w) (B.map (·⁻¹))
def ThetaTw : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (a : ℕ) (π : CuspSub L a),
    ∃ (π' : CuspSub L a) (T : π.V ≃ₗ[ℂ] π'.V), ∀ o φ, T (π.op (thetaOp o) φ) = π'.op o (T φ)
end PositivityTheory.NCmp


