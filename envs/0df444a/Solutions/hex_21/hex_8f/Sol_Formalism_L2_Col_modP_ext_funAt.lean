-- Prove2me | solution 1 for Formalism.L2.Col.modP.ext_funAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T00:54:19.284776+00:00
-- url     : https://prove2.me/submissions/8cf3edf3-0273-4599-aebb-17e5c308dc24

import Mathlib
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalRingCardinality_DataForms
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Definitions.hex_24.hex_d0.Def_Formalism_LocalToGlobal_Columns_AdjointFrobeniusPreservesRamified
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_c5.hex_03.Def_Formalism_LocalToGlobal_Columns_InputsLemmas
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Definitions.hex_6a.hex_e2.Def_Formalism_LocalToGlobal_Columns_DGamAut
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_78.hex_93.Def_Formalism_LocalToGlobal_Columns_Record
import Theorems.hex_de.hex_00.Thm_Formalism_L2_Col_modP_mk_osmul
import Theorems.hex_7b.hex_dc.Thm_Formalism_L2_Col_modP_ext_spec
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
namespace modP
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) (M : Submodule (𝓞 E) (Sp E n)) (g : Module.Dual (𝓞 E ⧸ P.asIdeal) (modP P M)) :
    FunAt P M (modP.ext P M g) where
  add := by
    intro x hx y hy
    obtain ⟨s, hs, hsx⟩ := (mem_locP P M x).1 hx
    obtain ⟨t, ht, hty⟩ := (mem_locP P M y).1 hy
    have hst : s * t ∉ P.asIdeal := fun h => (P.isPrime.mem_or_mem h).elim hs ht
    have h1 : (s * t) • x ∈ M := by rw [mul_comm, mul_smul]; exact M.smul_mem t hsx
    have h2 : (s * t) • y ∈ M := by rw [mul_smul]; exact M.smul_mem s hty
    have h3 : (s * t) • (x + y) ∈ M := by rw [smul_add]; exact M.add_mem h1 h2
    apply mul_left_cancel₀ (mk_ne_zero hst)
    rw [mul_add, modP.ext_spec P M g _ hst h3, modP.ext_spec P M g _ hst h1, modP.ext_spec P M g _ hst h2, ← map_add, ← map_add]
    congr 2
    exact Subtype.ext (smul_add _ _ _)
  smul := by
    intro a x hx
    obtain ⟨s, hs, hsx⟩ := (mem_locP P M x).1 hx
    have h1 : s • a • x ∈ M := by rw [smul_comm]; exact M.smul_mem a hsx
    apply mul_left_cancel₀ (mk_ne_zero hs)
    rw [modP.ext_spec P M g _ hs h1, mul_left_comm, modP.ext_spec P M g _ hs hsx, ← modP.mk_osmul]
    congr 2
    exact Subtype.ext (smul_comm _ _ _)
  off := by
    intro x hx
    unfold modP.ext
    rw [dif_neg fun h => hx ((mem_locP P M x).2 h)]
end modP
end Formalism.L2.Col
