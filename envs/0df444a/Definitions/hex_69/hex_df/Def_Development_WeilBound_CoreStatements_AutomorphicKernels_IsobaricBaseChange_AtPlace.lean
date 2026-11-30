-- Prove2me | Definitions.hex_69.hex_df.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_AtPlace
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_AtPlace
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T16:07:25.072669+00:00
-- url     : https://prove2.me/theorems/69dfba84-7f1a-4b4c-969f-c870bde57c63
-- title:
--   At Place
-- statement:
--   Definitions and structural lemmas for At Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/IsobaricBaseChange/AtPlace.lean

import Mathlib
import Definitions.hex_f1.hex_97.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeIsobaric_6c52b95f2f54e44b
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
namespace GlobalTheory.PfBCI
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
def AtPlace (π : Submodule ℂ (UA E n → ℂ)) {c : ℕ} {N : Fin c → ℕ} (h : ∑ i, N i = n)
    (σ : ∀ i (w : HeightOneSpectrum (𝓞 E)), SmIrr (GL (Fin (N i)) (w.adicCompletion E)))
    (w : HeightOneSpectrum (𝓞 E)) (P : SmIrr (GL (Fin n) (w.adicCompletion E))) : Prop :=
  GlobalTheory.SmGL.IsSubquotient P.ρ (locProd h w (σ · w)) ∧
  (IsUnramU π w → GlobalTheory.LGrp.IsSpherical P.ρ (GlobalTheory.LFun.KGL w n)) ∧
  (∀ (s : w.adicCompletion E →+* w.adicCompletion E) (ϖ : w.adicCompletion E) (q : ℕ),
    (∀ x : E, s (algebraMap E _ x) = algebraMap E _ (IsCMField.complexConj E x)) → IsUnramInv ϖ s q →
    ∀ α, HasSatAt π w s ϖ q α → GlobalTheory.LFun.HasSatGL w P.ρ (GlobalTheory.LGrp.bcParam n α)) ∧
  (IsSplitAt w → IsCompAlong π (locU n w) ((cLoc w).comp (locU n w).subtype) P.ρ)
end GlobalTheory.PfBCI
end


