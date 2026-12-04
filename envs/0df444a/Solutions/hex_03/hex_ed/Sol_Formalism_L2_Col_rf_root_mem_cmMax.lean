-- Prove2me | solution 1 for Formalism.L2.Col.rf_root_mem_cmMax
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:39:05.285843+00:00
-- url     : https://prove2.me/submissions/5d38ff6a-c174-46cf-ab1e-e2853dc5c316

import Mathlib
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_0f.hex_89.Def_Formalism_LocalToGlobal_Columns_RowFormsGood

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {X : Fields}
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) {c : X.K} {m : ℕ} (hm : 0 < m) (hc : c ^ m = 1) : c ∈ cmMax X.K := by
  intro σ
  have h1 : star c = c⁻¹ := eq_inv_of_mul_eq_one_left (star_mul_root hX.conjK hm hc)
  rw [h1, map_inv₀]
  have h2 : (σ c) ^ m = 1 := by rw [← map_pow, hc, map_one]
  exact Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one h2 hm.ne')
end Formalism.L2.Col
