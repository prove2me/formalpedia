-- Prove2me | solution 1 for Auto.aux_integrable_doublyCancellativeCSRawFubiniIntegrand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:04:55.792328+00:00
-- url     : https://prove2.me/submissions/bd3ba2c8-0eff-4d45-9606-659160f27fd8

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_cd.hex_3d.Thm_Auto_aux_integrable_doublyCancellativeCSOriginalIntegrand
public import Theorems.hex_e4.hex_db.Thm_Auto_aux_measurePreserving_doublyCancellativeCSRawBaseChange
public import Theorems.hex_1d.hex_2c.Thm_Auto_aux_doublyCancellativeCSOriginalIntegrand_comp_rawBaseChange
public import Theorems.hex_c5.hex_dd.Thm_Auto_aux_measurePreserving_doublyCancellativeCSRawFubiniReorder
public import Theorems.hex_e4.hex_3c.Thm_Auto_aux_doublyCancellativeCSRawFubiniIntegrand_comp_reorder

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k : ℕ)
    (rho : KKernel (k + 1)) (hrho : MemW0 rho) (phi : ℝ → ℝ) (hphi : MemW0 phi)
    (F : Fin (k + 1 + 1) → SchwartzMap (RealVector (k + 1 + 1)) ℝ) :
    Integrable (aux_doublyCancellativeCSRawFubiniIntegrand k rho phi F) := by
  have horig := aux_integrable_doublyCancellativeCSOriginalIntegrand
    (k + 1 + 1) (k + 1) (by omega) (by omega) rho hrho phi hphi F
  have hbase : Integrable (aux_doublyCancellativeCSRawBaseIntegrand k rho phi F) := by
    have hcomp :=
      (aux_measurePreserving_doublyCancellativeCSRawBaseChange k).integrable_comp_of_integrable
      horig
    rw [aux_doublyCancellativeCSOriginalIntegrand_comp_rawBaseChange] at hcomp
    exact hcomp
  have hcomp : Integrable (aux_doublyCancellativeCSRawFubiniIntegrand k rho phi F ∘
      aux_doublyCancellativeCSRawFubiniReorder k) := by
    rw [aux_doublyCancellativeCSRawFubiniIntegrand_comp_reorder]
    exact hbase
  have hinv := (aux_measurePreserving_doublyCancellativeCSRawFubiniReorder k).symm
    (aux_doublyCancellativeCSRawFubiniReorder k)
  have htarget := hinv.integrable_comp_of_integrable hcomp
  simpa [Function.comp_def] using htarget
end Auto
