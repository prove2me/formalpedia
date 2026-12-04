-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.PerConj.jM_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:21:50.668677+00:00
-- url     : https://prove2.me/submissions/f3051953-0097-497d-b43a-8b21b11ed2d4

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_6f.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CevInjective
import Theorems.hex_23.hex_a1.Thm_GlobalTheory_Mem_Col2_PerConj_cev_injective
import Theorems.hex_1d.hex_b7.Thm_GlobalTheory_Mem_Col2_PerConj_mt_law
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.PerConj
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Matrix
open scoped ComplexOrder
variable {E K ι : Type} [Field E] [NumberField E] [StarRing E] [Field K] [NumberField K] [StarRing K] [Fintype ι] {R : Ranks}
  {I : ChainIn E K ι R} (Q : PerIn I) (emb : ι → E →+* K) (σ : K →+* ℂ)
variable {Q}
namespace GlobalTheory.Mem.Col2.PerConj
theorem _root_.solution (hH : ∀ b, Q.H b = ⊤) : Function.Injective (jM Q emb σ) := by
  intro F G h
  apply Subtype.ext
  funext b d
  have h1 := cev_injective emb σ Q.sgT (congrFun h (Q.S'.cl b d))
  have h2 := mt_law emb σ hH F b (Q.S'.mv b d) (Q.S'.rep (Q.S'.cl b d))
  have h3 := mt_law emb σ hH G b (Q.S'.mv b d) (Q.S'.rep (Q.S'.cl b d))
  rw [Q.S'.mv_smul] at h2 h3
  rw [h2, h3]
  exact congrArg _ h1
end GlobalTheory.Mem.Col2.PerConj
