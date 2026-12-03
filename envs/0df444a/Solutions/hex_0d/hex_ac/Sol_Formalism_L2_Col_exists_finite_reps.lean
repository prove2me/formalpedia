-- Prove2me | solution 1 for Formalism.L2.Col.exists_finite_reps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T07:00:41.144184+00:00
-- url     : https://prove2.me/submissions/92fbeaab-b9f3-4e4f-a812-fe73c1d6b7e5

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
theorem _root_.solution {N : Submodule (𝓞 E) (Sp E n)} (hN : N.FG)
    (P : HeightOneSpectrum (𝓞 E)) :
    ∃ R : Set (Sp E n), R.Finite ∧ ∀ x ∈ N, ∃ r ∈ R, x - r ∈ P.asIdeal • N := by
  classical
  obtain ⟨S, hS⟩ := hN
  refine ⟨Set.range fun φ : S → 𝓞 E ⧸ P.asIdeal => ∑ b : S, (Quotient.out (φ b) : 𝓞 E) • b.1,
    Set.finite_range _, ?_⟩
  intro x hx
  rw [← hS] at hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_finset'.1 hx
  refine ⟨_, ⟨fun b => Ideal.Quotient.mk P.asIdeal (c b), rfl⟩, ?_⟩
  rw [← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [← sub_smul]
  refine Submodule.smul_mem_smul ?_ (hS ▸ Submodule.subset_span b.2)
  rw [← Ideal.Quotient.eq]
  exact (Quotient.out_eq' _).symm
end Formalism.L2.Col
