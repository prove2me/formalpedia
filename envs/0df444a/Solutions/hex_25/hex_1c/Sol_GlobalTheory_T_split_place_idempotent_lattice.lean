-- Prove2me | solution 1 for GlobalTheory.T.split_place_idempotent_lattice
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:24:25.332239+00:00
-- url     : https://prove2.me/submissions/e4715a4c-220a-4c4b-8def-775c9921118b

import Mathlib
import Definitions.hex_46.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceIdempotentLattice
import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_52.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceIdempotentLatticeStatement
import Theorems.hex_5b.hex_03.Thm_GlobalTheory_SplitPlaceIdem_exists_split_idem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
set_option maxHeartbeats 1000000
theorem solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E),
    B.IsGood σ → ∀ (v : Pl F), Formalism.MainNotions.SchurIrreducible.IsSplit (E := E) v →
    ∃ (e : AF F) (θ : AE F E), At (evFin F v) e ∧ evFin F v e = 1 ∧ e * e = e ∧ θ * θ = θ ∧ θ * cA σ θ = 0 ∧
      θ + cA σ θ = algebraMap (AF F) (AE F E) e ∧
      ∀ {d : ℕ} (W : Spc F E d), ∀ z ∈ GlobalTheory.InertSph.latAt W v, θ • z ∈ GlobalTheory.InertSph.latAt W v ∧ cA σ θ • z ∈ GlobalTheory.InertSph.latAt W v := by
  first | exact @GlobalTheory.SplitPlaceIdem.exists_split_idem | exact GlobalTheory.SplitPlaceIdem.exists_split_idem | (intros; apply GlobalTheory.SplitPlaceIdem.exists_split_idem <;> assumption)
