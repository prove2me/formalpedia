-- Prove2me | solution 1 for Formalism.L2.Col.mhl_intAt_of_prV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T17:37:46.62999+00:00
-- url     : https://prove2.me/submissions/e0f105bf-385d-4382-b4db-42e66cd0c7e6

import Mathlib
import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc
import Definitions.hex_c8.hex_08.Def_Formalism_LocalToGlobal_Columns_HeckeSpCount
import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_Columns_MtHeckeKv
import Definitions.hex_32.hex_37.Def_Formalism_LocalToGlobal_Columns_MtHeckeLoc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_aa.Thm_Formalism_L2_Col_updn_den
import Theorems.hex_fc.hex_e2.Thm_Formalism_UG_P_afsplit_prV_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.P
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {v : HeightOneSpectrum (𝓞 F)} {P : Pl E} (hov : IsOver v P) {a b : E ⊗[F] Formalism.L2.Herm.Af F}
    (h : prV (E := E) v a = prV (E := E) v b) (ha : IntAtA P a) : IntAtA P b := by
  obtain ⟨s, hs, hsa⟩ := ha
  obtain ⟨t, ht, htb⟩ := updn_den hov (iA F E (algebraMap (𝓞 E) E s) * b) (by
    rw [map_mul, ← h, ← map_mul]
    exact afsplit_prV_int v _ hsa)
  refine ⟨t * s, fun hm => (P.isPrime.mem_or_mem hm).elim ht hs, ?_⟩
  rw [map_mul, map_mul, mul_assoc]
  exact htb
end Formalism.L2.Col
