-- Prove2me | solution 1 for Formalism.IndefR.Fock.Der.quadratic_operator_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:46:38.428633+00:00
-- url     : https://prove2.me/submissions/b5c93841-0f51-4039-a048-9b2a0a1edbfd

import Definitions.hex_c7.hex_59.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_NormDeltaLowOfFockDeltaLow
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_06.hex_7a.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_QuadraticOperatorPureTensor
import Theorems.hex_66.hex_e8.Thm_Formalism_IndefR_Fock_Alg_ip_sum_left
import Theorems.hex_f4.hex_c7.Thm_Formalism_IndefR_Fock_Alg_ip_sum_right
import Theorems.hex_88.hex_40.Thm_Formalism_IndefR_Fock_Alg_ip_zero_left
import Theorems.hex_94.hex_27.Thm_Formalism_IndefR_Fock_Alg_ip_zero_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix MeasureTheory
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Der
open Formalism.IndefR.Fock.Sk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.IndefR.Fock.Alg Formalism.IndefR.Fock.CCR
variable {m n : ℕ}
variable {Sm : Set (Mx D m n → ℂ)} {aP aM : FVar D m n → (Mx D m n → ℂ) → (Mx D m n → ℂ)}
namespace Formalism.IndefR.Fock.Der
theorem _root_.solution [DecidableEq (FVar D m n)] (h : IsCCR Sm aP aM) {ip : (Mx D m n → ℂ) → (Mx D m n → ℂ) → ℂ}
    (hs : IsSesq Sm ip) (adj1 : ∀ k F G, F ∈ Sm → G ∈ Sm → ip (aP k F) G = ip F (aM k G))
    (adj2 : ∀ k F G, F ∈ Sm → G ∈ Sm → ip F (aP k G) = ip (aM k F) G) (τ : D.what₂.Tau)
    (N : Fin m × Fin n → Fin m × Fin n → ℂ) {f g : Mx D m n → ℂ} (hf : f ∈ Sm) (hg : g ∈ Sm)
    (hvf : ∀ k : Fin m × Fin n, aM (τ, k.1, k.2) f = 0) (hvg : ∀ k : Fin m × Fin n, aM (τ, k.1, k.2) g = 0) :
    ip (q1Op aP τ N f) g = 0 ∧ ip f (q1Op aP τ N g) = 0 := by
  constructor
  · unfold q1Op
    rw [ip_sum_left h hs _ _ _ (fun p _ => h.memP _ _ (h.memP _ _ hf)) hg]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [adj1 _ _ _ (h.memP _ _ hf) hg, hvg, ip_zero_right hs h.zero_mem (h.memP _ _ hf), mul_zero]
  · unfold q1Op
    rw [ip_sum_right h hs _ _ _ (fun p _ => h.memP _ _ (h.memP _ _ hg)) hf]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [adj2 _ _ _ hf (h.memP _ _ hg), hvf, ip_zero_left hs h.zero_mem (h.memP _ _ hg), mul_zero]
end Formalism.IndefR.Fock.Der
