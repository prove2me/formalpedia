-- Prove2me | solution 1 for Formalism.L2.DIV.nb_global
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:33:48.447783+00:00
-- url     : https://prove2.me/submissions/03572652-bcc9-49c1-8c3e-7b4986c0d1c9

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_21.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanLocalIff
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Theorems.hex_41.hex_ab.Thm_Formalism_L2_DIV_lc_iInf_locP
import Theorems.hex_1d.hex_19.Thm_Formalism_L2_DIV_nb_at_comm
import Theorems.hex_63.hex_d0.Thm_Formalism_L2_DIV_nb_transLat_eq
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix Pointwise
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
local notation "Ow" => Formalism.L2.Col.Ow
theorem solution {lam : ι → DomWeight n} {T : Submodule (𝓞 K) (Pol K ι n)} (hc : NbComm lam T)
    (M : ι → Submodule (𝓞 K) (Fin n → K)) (hM : ∀ τ, Submodule.IsLattice K (M τ)) :
    ∃ e : 𝓞 K, e ≠ 0 ∧ (∀ x ∈ transLat lam T M, e • x ∈ nabStd K lam) ∧
      (∀ x ∈ nabStd K lam, e • x ∈ transLat lam T M) := by
  obtain ⟨e, he, h1, h2⟩ := nb_at_comm hc M hM
  refine ⟨e, he, fun x hx => ?_, fun x hx => ?_⟩
  · rw [nb_transLat_eq, Submodule.mem_iInf] at hx
    have : e • x ∈ ⨅ w : HeightOneSpectrum (𝓞 K), Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (nabStd K lam) := by
      rw [Submodule.mem_iInf]
      exact fun w => h1 w x (hx w)
    rwa [lc_iInf_locP] at this
  · rw [nb_transLat_eq, Submodule.mem_iInf]
    exact fun w => h2 w x hx
