-- Prove2me | Definitions.hex_05.hex_d8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_DetGelfandMatrixEq
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_DetGelfandMatrixEq
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T15:33:02.875487+00:00
-- url     : https://prove2.me/theorems/05d8fff1-d73c-51d5-8ad1-f103bbedd377
-- title:
--   Det Gelfand Matrix Eq
-- statement:
--   Definitions and structural lemmas for Det Gelfand Matrix Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FrameReading/DetGelfandMatrixEq.lean

import Definitions.hex_86.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_GammaZetaNablaCancel
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Matrix
open scoped Classical
namespace PositivityTheory.Rg.BcB.F.gamma_zeta_nabla_cancel
namespace GelfH
def qm (S : Multiset ℂ) : ℂ[X] := (S.map fun c => 1 - C c * X).prod
def sh (M : Multiset ℂ) : Multiset ℂ := M.map (· + 1)
end GelfH
namespace GelfM
open PowerSeries
variable {n : ℕ}
def S (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ⟦X⟧ := Matrix.of fun i j => mk fun k => (A ^ k) i j
def M (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ⟦X⟧ := 1 - (PowerSeries.X : ℂ⟦X⟧) • A.map (fun a => (PowerSeries.C a : ℂ⟦X⟧))
def tot (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) : ℂ := ∑ a, ∑ b, (A ^ k) a b
end GelfM
namespace GelfM
open PowerSeries
variable {n : ℕ}
def M1 (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ⟦X⟧ :=
  M A + Matrix.replicateCol (Fin 1) (fun _ => -(PowerSeries.X : ℂ⟦X⟧)) * Matrix.replicateRow (Fin 1) (fun _ => (1 : ℂ⟦X⟧))
end GelfM
end PositivityTheory.Rg.BcB.F.gamma_zeta_nabla_cancel
end


