-- Prove2me | solution 1 for GlobalTheory.TwV.LbB.fst_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:13:00.38173+00:00
-- url     : https://prove2.me/submissions/f879f2f7-a535-48fc-b634-07c3977fb214

import Mathlib
import Definitions.hex_3e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSpBot
import Definitions.hex_2d.hex_9e.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SplitIntPI
import Definitions.hex_1e.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOne
import Definitions.hex_3e.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ToLEInvApply
import Definitions.hex_29.hex_59.Def_Formalism_LocalToGlobal_HermitianForms_RankEqFirstLevel
import Definitions.hex_1e.hex_6b.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_PtStep0
import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_6c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MulVecMemColSpan
import Theorems.hex_74.hex_91.Thm_Formalism_L2_G_split_integral_completion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.UG Formalism.L2.PairingIndexBounds.F
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.LbB
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {p n : ℕ} {G : GAtP p}
theorem solution (A : LocAt F E n G) (hW : LocInt A)
    (hAlg : ∀ v (a : (A.pl v).1.adicCompletion F), A.spl v ((1 : E) ⊗ₜ[F] a) = (a, a)) (v : Fin G.P.nV)
    (Lb : Submodule (𝓞 E) (Fin n → E)) (x : Fin n → E ⊗[F] (A.pl v).1.adicCompletion F)
    (hx : x ∈ Formalism.L2.Herm.locL (A.pl v).1 Lb) :
    (fun a => (A.eQ v).symm ((A.spl v (x a)).1)) ∈
      Submodule.span (G.P.W v) ((fun x : Fin n → E => fun k => A.iw v (x k)) '' (Lb : Set (Fin n → E))) := by
  unfold Formalism.L2.Herm.locL latS at hx
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨y, hy, rfl⟩ := hz
    exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero =>
    have : (fun a => (A.eQ v).symm ((A.spl v ((0 : Fin n → E ⊗[F] (A.pl v).1.adicCompletion F) a)).1)) = 0 := by
      funext a; simp
    rw [this]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have : (fun a => (A.eQ v).symm ((A.spl v ((x + y) a)).1)) =
        (fun a => (A.eQ v).symm ((A.spl v (x a)).1)) + (fun a => (A.eQ v).symm ((A.spl v (y a)).1)) := by
      funext a; simp
    rw [this]
    exact Submodule.add_mem _ hx hy
  | smul s x _ hx =>
    have hs := (split_integral_completion F E (A.pl v).1 (A.spl v) (hAlg v) s).1 s.2
    obtain ⟨c, hc⟩ := (hW v ((A.eQ v).symm ((A.spl v s).1))).2 (by rw [RingEquiv.apply_symm_apply]; exact hs.1)
    have : (fun a => (A.eQ v).symm ((A.spl v ((s • x) a)).1)) = c • (fun a => (A.eQ v).symm ((A.spl v (x a)).1)) := by
      funext a
      rw [Pi.smul_apply, Subring.smul_def, smul_eq_mul, map_mul, Prod.fst_mul, map_mul, Pi.smul_apply, Algebra.smul_def, hc]
    rw [this]
    exact Submodule.smul_mem _ c hx
