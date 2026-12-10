-- Prove2me | solution 1 for Formalism.L2.Col.XpV.norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T00:59:22.212002+00:00
-- url     : https://prove2.me/submissions/be6cfad7-a158-447f-bb2d-a8c0add77674

import Definitions.hex_86.hex_a6.Def_Formalism_LocalToGlobal_Columns_TiedXp
import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_73.hex_9a.Def_Formalism_LocalToGlobal_Columns_TiedValRat
import Definitions.hex_8c.hex_ea.Def_Formalism_LocalToGlobal_Columns_TiedValFi
import Definitions.hex_9d.hex_eb.Def_Formalism_LocalToGlobal_Columns_TiedValLat
import Definitions.hex_97.hex_c1.Def_Formalism_LocalToGlobal_Columns_TiedValNorm
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_a4.hex_bd.Def_Formalism_LocalToGlobal_Columns_TiedXpV
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_ba.hex_b6.Thm_Formalism_L2_Col_Val_lat
import Theorems.hex_34.hex_71.Thm_Formalism_L2_Col_evFr_eq_fnOf
import Theorems.hex_26.hex_c4.Thm_Formalism_L2_Col_evFr_injective
import Theorems.hex_82.hex_31.Thm_Formalism_L2_Col_vn_inv_natCast_re
import Theorems.hex_3f.hex_49.Thm_Formalism_L2_Col_vn_norm_round
import Theorems.hex_dc.hex_da.Thm_Formalism_L2_Forms_nfAll_shW
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (ΛM : LevFam X.E X.K (R.N R.m - 1) Pr.vGs)
variable (hc : CMData X.F X.E) (hX : X.Ok) (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x))
  (hS : DecoPtSurj hc (R.N R.m - 1) (∅ : Finset (Pl X.E)) Pr.vGs)
namespace Formalism.L2.Col
namespace XpV
theorem _root_.solution (Q : PCrd W ΛM σ₀) : XpV.Norm W ΛM hX σ₀ hσ Q := by
  obtain ⟨⟨J, f, bad, emb, lat, l0, rfl, rfl, rfl, rfl, rfl, rfl⟩, lt, rfl⟩ := Q
  intro s x Pc hPc o ho
  have hval : ∀ c, (x.1 ((ptGSD W ΛM).outSec.rep c) : VV X.K W.sgTrue).1 = Pc c := by
    intro c
    apply evFr_injective (gramC (1 : Matrix (Fin (R.N R.m - 1)) (Fin (R.N R.m - 1)) X.E) (embAt σ₀ X.emb)) (shiftOf W.sgTrue) σ₀
      (stdFrC _)
    rw [evFr_eq_fnOf, evFr_eq_fnOf]
    exact hPc c
  have h := vn_norm_round W.sgTrue (fun d : DecoSet X.E (R.N R.m - 1) ∅ Pr.vGs => d.1.N) ΛM.inv (ptOk W ΛM hX)
    (ptRat W ΛM hX) s o ho x
  refine h.trans ?_
  let _ := (ptOk W ΛM hX).fintypeCl
  refine Finset.sum_congr rfl fun c _ => ?_
  have hv : (x.1 ((formGSD (roundPk X W.sgTrue fun d : DecoSet X.E (R.N R.m - 1) ∅ Pr.vGs => d.1.N) ΛM.inv).outSec.rep c) :
      VV X.K W.sgTrue).1 = Pc c := hval c
  have h2 : ∀ p q, nfAll W.sgTrue p q = nfAll W.sgW p q := by
    intro p q
    have h3 : W.sgTrue = fun τ => shW (W.sgW τ) ((R.m * (R.t + 1) / 2 : ℕ) : ℤ) := funext fun τ => xp_sgTrue_eq (W.row τ)
    rw [h3]
    exact nfAll_shW _ _ _ _
  rw [hv, h2, vn_inv_natCast_re]
end XpV
end Formalism.L2.Col
