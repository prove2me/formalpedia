-- Prove2me | solution 3 for Formalism.MainNotions.G.CmpJ.Charts.cmpGlL_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:51:10.053897+00:00
-- url     : https://prove2.me/submissions/6a500445-d687-4e8f-839e-2019283b5165

import Definitions.hex_b7.hex_74.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CmpCMemMIff
import Definitions.hex_50.hex_9a.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CompFintype
import Definitions.hex_f9.hex_07.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IsUnitDetBlockPreimage
import Definitions.hex_f2.hex_e8.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_CmpGlMemMIff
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.MainNotions.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : ℕ} {Tau : Type} [Fintype Tau] {LL : Type} [Field LL] {p : ℕ}
attribute [instance] Charts.fin
variable {σ : E →ₐ[F] E} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {emb : Tau → E →+* ℂ} {embLL : LL →+* ℂ} {G : GAtP p} {V : Type} [AddCommGroup V] [Module LL V]
open Formalism.MainNotions.G.CmpJ.Charts
variable (X : Charts σ J T f bad emb embLL G V) (e : LL →+* G.Kf) (pos : (Σ v : Fin G.P.nV, Fin (G.P.n' v)) ≃ Tau)
variable {X e pos}
theorem solution (tE : Tau → E →+* LL) (hc : ∀ τ x, emb τ (σ x) = starRingEnd ℂ (emb τ x)) (H : ∀ β, X.Hyp e pos tE β)
    (x : V) : cmpGlL tE hc H x = X.cmpGl e pos x := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold cmpGlL; try unfold X.cmpGl; try unfold pos; first | rfl | simp_all | ring | omega | grind | aesop)
