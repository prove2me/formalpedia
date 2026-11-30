-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.tie_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:10:54.896771+00:00
-- url     : https://prove2.me/submissions/c4162ab8-5a5d-4dd4-a183-7b2215659ba1

import Definitions.hex_bf.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellDef
import Definitions.hex_5f.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellInv
import Definitions.hex_3b.hex_6c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellBru
import Definitions.hex_79.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellMono
import Definitions.hex_4c.hex_9e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellPt
import Definitions.hex_f9.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellSchur
import Definitions.hex_55.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellGeo
import Definitions.hex_0b.hex_26.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SplittingAdmissibleOfTermData
import Definitions.hex_34.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellFin
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.LatticeGluingRadicals NumberField Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
    (hc : CMData F E) (x : E) : algebraMap F E (Algebra.trace F E x) = x + star x := by
  classical

  have hfix : ∀ c : F, star (algebraMap F E c) = algebraMap F E c :=
    fun c => (hc.fixed _).2 ⟨c, rfl⟩
  haveI : FiniteDimensional F E := Module.finite_of_finrank_pos (by rw [hc.deg2]; norm_num)
  let s : E ≃ₐ[F] E :=
    { toFun := star
      invFun := star
      left_inv := star_star
      right_inv := star_star
      map_mul' := fun a b => by rw [star_mul, mul_comm]
      map_add' := star_add
      commutes' := hfix }
  have hs1 : s ≠ 1 := by
    intro h
    have hbot : (⊥ : Subalgebra F E) = ⊤ := by
      refine eq_top_iff.2 fun a _ => ?_
      have ha : star a = a := DFunLike.congr_fun h a
      obtain ⟨c, hc'⟩ := RingHom.mem_range.1 ((hc.fixed a).1 ha)
      exact Algebra.mem_bot.2 ⟨c, hc'⟩
    have h1 : Module.finrank F E = 1 := Subalgebra.bot_eq_top_iff_finrank_eq_one.1 hbot
    rw [hc.deg2] at h1
    exact absurd h1 (by norm_num)
  have hle : Fintype.card (E ≃ₐ[F] E) ≤ Module.finrank F E := by
    first
      | exact AlgEquiv.card_le
      | exact (Fintype.card_congr (algEquivEquivAlgHom F E)).le.trans AlgHom.card_le
  have hpair : ({1, s} : Finset (E ≃ₐ[F] E)).card = 2 := Finset.card_pair (Ne.symm hs1)
  have hcard : Fintype.card (E ≃ₐ[F] E) = 2 := by
    have hge : ({1, s} : Finset (E ≃ₐ[F] E)).card ≤ Fintype.card (E ≃ₐ[F] E) :=
      Finset.card_le_univ _
    rw [hc.deg2] at hle
    omega
  haveI : IsGalois F E := by
    first
      | exact IsGalois.of_card_aut_eq_finrank F E (by rw [Nat.card_eq_fintype_card, hcard, hc.deg2])
      | exact IsGalois.of_card_aut_eq_finrank F E (by rw [hcard, hc.deg2])
  have huniv : (Finset.univ : Finset (E ≃ₐ[F] E)) = {1, s} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, hcard, hpair]
  first
    | rw [trace_eq_sum_automorphisms]
    | rw [Algebra.trace_eq_sum_automorphisms]
  rw [huniv, Finset.sum_pair (Ne.symm hs1)]
  try rfl
end Formalism.MainNotions.BridgeLemma
