-- Prove2me | solution 1 for GlobalTheory.StdFrameCong.finCong_of_cong
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:27:43.183345+00:00
-- url     : https://prove2.me/submissions/10e6daec-6f9e-40ed-826a-ebcadf0a2609

import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_46.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCongruenceLevelMapsIntoLatticeCongruence
import Theorems.hex_87.hex_d1.Thm_GlobalTheory_StdFrameCong_conj_mul
import Theorems.hex_37.hex_a8.Thm_GlobalTheory_StdFrameCong_permMatrix_mem_Umax
import Theorems.hex_60.hex_23.Thm_GlobalTheory_StdFrameCong_pj_latHat_eq
import Theorems.hex_fe.hex_04.Thm_GlobalTheory_StdFrameCong_selfDual_lattice_coords_smul_ringOfIntegers_mem
import Theorems.hex_18.hex_0c.Thm_GlobalTheory_StdFrameCong_signAt_mem_Umax
import Theorems.hex_a8.hex_f4.Thm_GlobalTheory_StdFrameCong_sub_one_mulVec_mem
import Theorems.hex_04.hex_b5.Thm_GlobalTheory_StdFrameCong_swapCast_symm_smul_mem
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
namespace GlobalTheory.StdFrameCong
open ReciprocityTheory.Aut
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
end GlobalTheory.StdFrameCong
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
namespace GlobalTheory.StdFrameCong
open ReciprocityTheory.Aut
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
end GlobalTheory.StdFrameCong
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.StdFrameCong
open ReciprocityTheory.Aut
theorem solution {D : D7} {V : HSp D} {n : ℕ} {P : principalLevelFrame.RowPsi V n}
    {hF : D.host.F = maximalRealSubfield D.host.E} (hS : StdFrame hF P) (N : ℕ) (κ : Formalism.AUTREP.GAf D.host.E n)
    (hκ : Formalism.L2.NG.Cong D.host.E n (2 * N) κ) : GlobalTheory.Member.FinCong V N (P.ψ κ) := by
  obtain ⟨⟨β, β', hββ', hβ'β, hmat⟩, hK⟩ := hS
  have hU : ∀ κ : Formalism.AUTREP.GAf D.host.E n, κ ∈ Umax D.host.E n →
      Keeps (swapCast hF).symm.toRingHom β β' (Formalism.MainNotions.StandardLattice.latHat D.host.F D.host.E (L0c D V))
        (κ.1 : Matrix (Fin n) (Fin n) (AL D.host.E)) := fun κ h y hy => by
    have e1 := (((hK κ).1 h).2.1 y).1 hy
    rw [hmat κ] at e1
    exact e1
  intro z hz
  rw [pj_latHat_eq] at hz ⊢
  obtain ⟨w, hw, hw'⟩ := sub_one_mulVec_mem (e := (swapCast hF).symm.toRingHom) hββ' hβ'β
    (Formalism.MainNotions.StandardLattice.latHat D.host.F D.host.E (L0c D V)) (ALint D.host.E)
    (fun c hc w hw => swapCast_symm_smul_mem hF (L0c D V) (selfDual_lattice_coords_smul_ringOfIntegers_mem V) hc hw)
    (fun j => hU (ofUnitary _ (signAt_unitary j)) (signAt_mem_Umax j))
    (fun i j X hX y hy => by
      unfold Keeps at hX
      rw [conj_mul hβ'β, ← Matrix.mulVec_mulVec]
      exact hU (ofUnitary _ (permMatrix_unitary (Equiv.swap i j))) (permMatrix_mem_Umax (Equiv.swap i j)) _ (hX y hy))
    N _ hκ.2 z hz
  refine ⟨w, hw, ?_⟩
  show finMat D.sp.cm.sig V.gram (P.ψ κ) *ᵥ z - z = N • w
  rw [hmat κ]
  exact hw'
