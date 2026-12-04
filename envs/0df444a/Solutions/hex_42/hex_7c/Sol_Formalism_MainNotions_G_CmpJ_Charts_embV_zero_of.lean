-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.Charts.embV_zero_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:53:24.647655+00:00
-- url     : https://prove2.me/submissions/c0800ebe-30eb-40cc-84cb-5ab5302d03ec

import Definitions.hex_b7.hex_74.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CmpCMemMIff
import Definitions.hex_50.hex_9a.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CompFintype
import Definitions.hex_f9.hex_07.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IsUnitDetBlockPreimage
import Definitions.hex_f2.hex_e8.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_CmpGlMemMIff
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f0.hex_b5.Thm_P2M_Formalism_L2_G_Cmp_frames_tr__6c0e431607fd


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
namespace Formalism.MainNotions.G.CmpJ.Charts
theorem _root_.solution {tE : Tau → E →+* LL} {β : X.Cb} (H : X.Hyp e pos tE β)
    (hc : ∀ τ x, emb τ (σ x) = starRingEnd ℂ (emb τ x)) (x : V) (hx : X.cmpB e pos β x = 0) : X.embV β x = 0 := by
  funext c z'
  obtain ⟨i, g, γ, κ, hγ, hpt⟩ := H.ptAll c
  obtain ⟨z, hz⟩ := frames_tr' emb hc γ hγ z'
  let L : G.P.Tup := fun v => colSpan (G.P.W v) (g v : Matrix (Fin (G.P.m + 1)) (Fin (G.P.m + 1)) (G.P.Qq v))
  have hL : G.P.IsLatTup L := fun v => ⟨_, (Matrix.isUnit_iff_isUnit_det _).1 (g v).isUnit, rfl⟩
  have h0 : MvPolynomial.map e (valC (X.S β) emb embLL (X.gat β) (X.A β) pos (X.embV β) (X.yc β) x i L) = 0 := by
    have := congrFun (congrFun hx i) L
    unfold cmpB cmpC at this
    rwa [if_pos hL] at this
  have h1 : valC (X.S β) emb embLL (X.gat β) (X.A β) pos (X.embV β) (X.yc β) x i L = 0 :=
    MvPolynomial.map_injective e e.injective (by rw [h0, map_zero])
  have h2 := (valC_spec H.ex x i L hL).2 g (fun _ => rfl) c γ hγ κ hpt z z' hz
  rw [h1, map_zero, map_zero] at h2
  have h3 : ((X.S β).chi κ : ℂ) ≠ 0 := ((X.S β).chi κ).ne_zero
  exact (mul_eq_zero.1 h2.symm).resolve_left h3
end Formalism.MainNotions.G.CmpJ.Charts
