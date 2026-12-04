-- Prove2me | solution 1 for Formalism.L2.SG.Pf.UnipB.kg_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:04:47.44684+00:00
-- url     : https://prove2.me/submissions/94579af0-8996-4b52-8ff9-a8db18a57f40

import Mathlib
import Definitions.hex_09.hex_29.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipRat
import Definitions.hex_f7.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipLatPf
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipStmt
import Definitions.hex_6b.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipLatStmt
import Definitions.hex_e5.hex_08.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsDifferentialLattice
import Definitions.hex_24.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_PrincipalCongruenceMemLevel
import Theorems.hex_a8.hex_3f.Thm_Formalism_L2_SG_Pf_UnipB_natsmul_mem_Lf
import Theorems.hex_3e.hex_d0.Thm_Formalism_L2_SG_Pf_UnipB_kg_rat
import Theorems.hex_0a.hex_8a.Thm_Formalism_L2_SG_Pf_unitaryCongruence_fmat_inv_mul
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_f0.hex_7f.Thm_PI_WAU_B_fmat_inv_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.UnipB
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Unip
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf.UnipB
theorem _root_.solution {g cL dL : ℕ} (hcL : ∀ w ∈ X.B.I.Lf, ∀ i, iE X (cL : X.B.I.E) * w i ∈ IntAf X.B.I.F X.B.I.E)
    (hdL : ∀ i, ((dL : X.B.I.E) • Pi.single i 1 : Fin X.B.I.n → X.B.I.E) ∈ X.B.I.L)
    {x : X.B.I.Gf} {M M' : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E}
    (hx : X.B.I.fmat x = M.map (iE X)) (hx' : X.B.I.fmat x⁻¹ = M'.map (iE X))
    (hM : IntDiv (g * cL * dL) (M - 1)) (hM' : IntDiv (g * cL * dL) (M' - 1)) : x ∈ X.B.I.Kg g := by
  have h1 := kg_rat X hcL hdL hM
  have h2 := kg_rat X hcL hdL hM'
  have hmov : ∀ {N : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E},
      (∀ y ∈ X.B.I.Lf, ∃ z ∈ X.B.I.Lf, (N.map (iE X) - 1) *ᵥ y = (g : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • z) →
      ∀ y ∈ X.B.I.Lf, N.map (iE X) *ᵥ y ∈ X.B.I.Lf := by
    intro N hN y hy
    obtain ⟨z, hz, e⟩ := hN y hy
    have e2 : N.map (iE X) *ᵥ y = y + (N.map (iE X) - 1) *ᵥ y := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
    rw [e2, e]
    exact add_mem hy (natsmul_mem_Lf X g hz)
  refine ⟨fun y => ⟨fun hy => ?_, fun hy => ?_⟩, fun y hy => ?_⟩
  · show X.B.I.fmat x *ᵥ y ∈ X.B.I.Lf
    rw [hx]; exact hmov h1 y hy
  · have hy' : X.B.I.fmat x *ᵥ y ∈ X.B.I.Lf := hy
    have e : y = X.B.I.fmat x⁻¹ *ᵥ (X.B.I.fmat x *ᵥ y) := by
      rw [Matrix.mulVec_mulVec, Cut.fmat_inv_mul, Matrix.one_mulVec]
    rw [e, hx']
    exact hmov h2 _ hy'
  · rw [hx]; exact h1 y hy
end Formalism.L2.SG.Pf.UnipB
