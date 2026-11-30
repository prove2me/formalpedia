-- Prove2me | solution 1 for DirichletTransform.TwoVariable.tendsto_regRIntegral_confluent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:04:31.367499+00:00
-- url     : https://prove2.me/submissions/bd5f2054-aa12-42b5-bfcd-9633acd411f6

module
public import Definitions.hex_e8.hex_e3.Def_Carlson_TwoVariable_S_Basic
public import Definitions.hex_9a.hex_5b.Def_Carlson_TwoVariable_R_Basic
public import Definitions.hex_01.hex_2b.Def_Carlson_R_Confluence
public import Definitions.hex_05.hex_a9.Def_Carlson_TwoVariable_S
public import Theorems.hex_42.hex_08.Thm_DirichletTransform_tendsto_regCarlsonRIntegral_confluent


set_option autoImplicit true
@[expose] public section
open Complex Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution (b₀ b₁ z₀ z₁ : ℂ)
    (hb : pair b₀ b₁ ∈ mvBetaConvergent) :
    Tendsto (fun n : ℕ ↦ regRIntegral n b₀ b₁ (1 + z₀ / n) (1 + z₁ / n)) atTop
      (𝓝 (regSIntegral b₀ b₁ z₀ z₁)) := by
  convert tendsto_regCarlsonRIntegral_confluent (pair b₀ b₁) (pair z₀ z₁) hb using 1
  funext n
  congr 2
end DirichletTransform.TwoVariable
