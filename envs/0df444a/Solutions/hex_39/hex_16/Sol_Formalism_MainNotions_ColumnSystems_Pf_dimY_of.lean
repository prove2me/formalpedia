-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.dimY_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:47:15.595907+00:00
-- url     : https://prove2.me/submissions/b7a2934c-fa20-4337-a604-4ee195f182ed

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_9c.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CardEqChainSum
import Theorems.hex_cf.hex_6b.Thm_Formalism_MainNotions_ColumnSystems_Pf_psiK_li
import Theorems.hex_f6.hex_ef.Thm_Formalism_MainNotions_ColumnSystems_Pf_tx_finite
import Theorems.hex_e6.hex_b1.Thm_Formalism_MainNotions_ColumnSystems_Pf_exists_bound
import Theorems.hex_9d.hex_42.Thm_Formalism_MainNotions_ColumnSystems_Pf_one_cond
import Theorems.hex_ec.hex_4e.Thm_Formalism_MainNotions_ColumnSystems_Pf_span_eq_Yjt
import Theorems.hex_72.hex_7b.Thm_Formalism_MainNotions_ColumnSystems_Pf_card_eq_chainSum
import Theorems.hex_6a.hex_26.Thm_Formalism_MainNotions_G_GLWeightTheory_dvr_fraction_field_charZero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.PolBridge
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {N r : ℕ} [NeZero r]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {D : Formalism.BasicNotions.D7} (hA2 : Formalism.MainNotions.CovariantDegrees.HyperplaneRank D) (hA3 : Formalism.MainNotions.CovariantDegrees.DefiniteRankOne D) (hSt : StWeylAt) :
    DimYAt := by
  intro p _ O _ _ _ S N r _ LL q J M hJ
  have hp : p.Prime := Fact.out
  have hKz : CharZero (KK O) := dvr_fraction_field_charZero S hp
  obtain ⟨hli, hspan⟩ := hA2 O N r (⟨LL.vec⟩ : Letters (Fin N)) LL.deg
  have hli' : LinearIndependent O (psiR (r := r) O LL) := hli
  have hrange : Submodule.span O (Set.range (psiR (r := r) O LL)) = Pol O r LL.deg := by
    rw [← hspan]
    congr 1
    ext G
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨x.1.1, x.1.2, x.2, rfl⟩
    · rintro ⟨P, I, h, rfl⟩; exact ⟨⟨(P, I), h⟩, rfl⟩
  have hfin : Finite (Tx r LL) := tx_finite LL hli' hrange
  obtain ⟨Bd, hBd⟩ := exists_bound (r := r) (Lt := (⟨LL.vec⟩ : Letters (Fin N))) (B := LL.deg)
  have hC1 := one_cond D LL hrange hspan (fun th M => (hA3 p O S N r _ LL.deg th M).1) Bd hBd J M hJ
  have hY := span_eq_Yjt LL hli' hrange J M hC1
  have hliC : LinearIndependent (KK O) (fun x : {x : Tx r LL // x ∈ sAll LL J M} => psiR (KK O) LL x.1) :=
    (psiK_li LL hli').comp _ Subtype.val_injective
  have hrangeC : Set.range (fun x : {x : Tx r LL // x ∈ sAll LL J M} => psiR (KK O) LL x.1) =
      psiR (KK O) LL '' sAll LL J M := by
    ext F
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨x.1, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  have hfr : Module.finrank (KK O) (Yjt (KK O) (r := r) LL J M) = Nat.card {x : Tx r LL // x ∈ sAll LL J M} := by
    rw [← hY, ← hrangeC]
    exact Module.finrank_eq_nat_card_basis (Module.Basis.span hliC)
  rw [hfr]
  exact card_eq_chainSum hSt LL J M
end Formalism.MainNotions.ColumnSystems.Pf
