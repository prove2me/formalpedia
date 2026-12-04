-- Prove2me | solution 1 for Formalism.L2.Ker.inB_capInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:47:47.83934+00:00
-- url     : https://prove2.me/submissions/1e3d38c1-b40c-4143-87d8-8c8c8e9421bc

import Mathlib
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_9f.hex_91.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchMap
import Definitions.hex_14.hex_2a.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Numeric
import Definitions.hex_1a.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_StdDual
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_ba.hex_52.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardIntegralLatticeExists
import Definitions.hex_59.hex_62.Def_Formalism_LocalRingCardinality_FactDelDualNabla
import Definitions.hex_a8.hex_5b.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchScale
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Theorems.hex_ba.hex_11.Thm_Formalism_L2_Ker_inB_comm_Zop
import Theorems.hex_df.hex_63.Thm_Formalism_L2_Ker_inB_lift
import Theorems.hex_3d.hex_66.Thm_Formalism_BranchingDeterminantCap_bmK_ZW
import Theorems.hex_7f.hex_97.Thm_Formalism_BranchingDeterminantCap_bmK_Zc
import Theorems.hex_52.hex_b2.Thm_Formalism_BranchingDeterminantCap_bmK_io
import Theorems.hex_d8.hex_f9.Thm_Formalism_BranchingDeterminantCap_bmK_liftW
import Theorems.hex_38.hex_4a.Thm_Formalism_BranchingDeterminantCap_bmK_mem_alt
import Theorems.hex_d7.hex_02.Thm_Formalism_BranchingDeterminantCap_bmK_rel_ex
import Theorems.hex_ee.hex_dc.Thm_Formalism_BranchingDeterminantCap_bmK_xi
import Theorems.hex_64.hex_50.Thm_Formalism_BranchingDeterminantCap_bmLift_rowAct
import Theorems.hex_b5.hex_9d.Thm_Formalism_BranchingDeterminantCap_bmLift_xi
import Theorems.hex_50.hex_32.Thm_Formalism_BranchingDeterminantCap_bm_IL_of
import Theorems.hex_dd.hex_c1.Thm_Formalism_BranchingDeterminantCap_bm_rowAct_comm_bmEL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
noncomputable section
set_option linter.unusedSimpArgs false
open MvPolynomial NumberField
open scoped Matrix
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.GradedWeylDivisibility Formalism.BranchingDeterminantCap
namespace Formalism.L2.Ker
theorem _root_.solution {n : ℕ} (lam sg : Fin n → ℕ) (hI : Formalism.BranchingDeterminantCap.Interlace (lamZ lam) (fun i => (sg i : ℤ))) :
    ∃ io : ↥(dualWeyl ℚ n n sg) →ₗ[ℚ] MvPolynomial (Fin (n + 1) × Fin n) ℚ,
      (∀ f, io f ∈ dualWeyl ℚ (n + 1) n lam) ∧
      (∀ (g : Matrix (Fin n) (Fin n) ℚ) (f f' : ↥(dualWeyl ℚ n n sg)),
        (f' : MvPolynomial (Fin n × Fin n) ℚ) = rowAct ℚ g (f : MvPolynomial (Fin n × Fin n) ℚ) →
          io f' = rowAct ℚ (extM ℚ g) (io f)) ∧
      (∀ h : ↥(dualWeyl ℚ n n sg), (h : MvPolynomial (Fin n × Fin n) ℚ) = hw ℚ le_rfl sg →
        io h = ((cCap (lamZ lam) (fun i => (sg i : ℤ)) : ℤ) : ℚ) • xiB ℚ lam sg) ∧
      (∀ v₀ ∈ dualWeyl ℤ n n sg, ∀ hv : map (Int.castRingHom ℚ) v₀ ∈ dualWeyl ℚ n n sg,
        ∃ w₀ : MvPolynomial (Fin (n + 1) × Fin n) ℤ, io ⟨map (Int.castRingHom ℚ) v₀, hv⟩ = map (Int.castRingHom ℚ) w₀) := by
  have hIL := bm_IL_of lam sg hI
  obtain ⟨io, hio⟩ := bmK_io (R := ℚ) lam sg hI
  refine ⟨io, ?_, ?_, ?_, ?_⟩
  · intro f
    obtain ⟨G, hG⟩ := bmK_rel_ex lam sg hIL f
    rw [hio f G hG]
    exact (bmK_mem_alt.1 (bmK_ZW lam sg _ _ (bmK_liftW hG))).1
  · intro g f f' hff'
    obtain ⟨G, hG⟩ := bmK_rel_ex lam sg hIL f
    have hG' : bmRel ℚ n lam sg f' (rowAct ℚ (extM ℚ g) G) := by
      unfold bmRel at *
      rw [hff']
      exact bmLift_rowAct g hG
    rw [hio f G hG, hio f' _ hG']
    exact (LinearMap.congr_fun (bmK_Zc ℚ n lam sg _ (bm_rowAct_comm_bmEL ℚ n g)).eq G).symm
  · intro h hh
    have hG' : bmRel ℚ n lam sg h (xiB ℚ lam sg) := by
      unfold bmRel
      rw [hh]
      exact bmLift_xi lam sg hIL
    rw [hio h _ hG']
    exact bmK_xi lam sg hI
  · intro v₀ hv₀ hv
    obtain ⟨G, hG⟩ := bmK_rel_ex (R := ℤ) lam sg hIL ⟨v₀, hv₀⟩
    have hG' : bmRel ℚ n lam sg ⟨map (Int.castRingHom ℚ) v₀, hv⟩ (map (Int.castRingHom ℚ) G) := by
      unfold bmRel at *
      exact inB_lift lam _ v₀ G hG
    refine ⟨bmZop ℤ n lam sg G, ?_⟩
    rw [hio _ _ hG']
    exact (inB_comm_Zop n lam sg G).symm
end Formalism.L2.Ker
