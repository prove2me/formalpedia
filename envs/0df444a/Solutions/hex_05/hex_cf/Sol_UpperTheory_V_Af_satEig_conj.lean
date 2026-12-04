-- Prove2me | solution 1 for UpperTheory.V.Af.satEig_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:31:11.907689+00:00
-- url     : https://prove2.me/submissions/3082a963-d92b-4d78-a4a9-15d5caffb0e9

import Mathlib
import Definitions.hex_33.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HasCohomology
import Definitions.hex_4e.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ConjSep
import Theorems.hex_cb.hex_f4.Thm_UpperTheory_V_Af_satEig_eq_algSat
import Theorems.hex_86.hex_51.Thm_UpperTheory_V_Af_esymm_map_ringEquiv
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.LFun
open UpperTheory UpperTheory.V UpperTheory.V.Af
namespace UpperTheory.V.Af
theorem _root_.solution {q : ℕ} (hq : q ≠ 0) {n : ℕ} {σ : ℂ ≃+* ℂ} {B B' : Multiset ℂˣ}
    (h : algSat n q B' = (algSat n q B).map σ) (j : ℕ) : satEig q n B' j = σ (satEig q n B j) := by
  rw [satEig_eq_algSat hq, satEig_eq_algSat hq, h, esymm_map_ringEquiv, map_mul, map_inv₀, map_pow, map_natCast]
end UpperTheory.V.Af
