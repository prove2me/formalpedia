-- Prove2me | Definitions.hex_a9.hex_c8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_AnnihilatorDuality
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_AnnihilatorDuality
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T20:59:02.64893+00:00
-- url     : https://prove2.me/theorems/a9c8468e-167b-5b26-9fc6-03d4e2fea3e9
-- title:
--   Annihilator Duality
-- statement:
--   Definitions and structural lemmas for Annihilator Duality, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalCharacterIntegrals/AnnihilatorDuality.lean

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_1e.hex_ea.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_nM_add_le
import Theorems.hex_59.hex_9a.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_nM_neg
import Theorems.hex_e4.hex_9b.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_nM_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.SiegelWeilFormula.SwLocFin.DualA
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc Filter Topology
open scoped TensorProduct Matrix
set_option linter.unusedSectionVars false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
instance secondCountable_mat (v : HeightOneSpectrum (𝓞 F)) (p q : ℕ) :
    SecondCountableTopology (Matrix (Fin p) (Fin q) (Fv F v ⊗[F] E)) :=
  inferInstanceAs (SecondCountableTopology (Fin p → Fin q → Fv F v ⊗[F] E))
instance secondCountable_herm (v : HeightOneSpectrum (𝓞 F)) (σ : E →ₐ[F] E) (n : ℕ) :
    SecondCountableTopology (HermR (Fv F v) σ n) :=
  TopologicalSpace.Subtype.secondCountableTopology (HermR (Fv F v) σ n : Set (Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)))
section Pair
variable (R : Type) [CommRing R] [Algebra F R] {n : ℕ}
end Pair
variable {v : HeightOneSpectrum (𝓞 F)}
section Inv
end Inv
variable (v)
def ballH (σ : E →ₐ[F] E) (n : ℕ) (R : ℝ) (hR : 0 ≤ R) : AddSubgroup (HermR (Fv F v) σ n) where
  carrier := {b | nM v b.1 ≤ R}
  zero_mem' := by
    show nM v (0 : Fin n → Fin n → Fv F v ⊗[F] E) ≤ R
    rw [nM_zero]; exact hR
  add_mem' := fun {a b} ha hb => (nM_add_le a.1 b.1).trans (max_le ha hb)
  neg_mem' := fun {a} ha => (le_of_eq (nM_neg (v := v) (a.1 : Fin n → Fin n → Fv F v ⊗[F] E))).trans ha
section Units
variable {v}
end Units
section Cont
variable {v}
end Cont
end PositivityTheory.SiegelWeilFormula.SwLocFin.DualA


