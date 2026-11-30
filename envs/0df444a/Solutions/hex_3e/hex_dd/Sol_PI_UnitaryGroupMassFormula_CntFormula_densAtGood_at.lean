-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.densAtGood_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:51:40.151134+00:00
-- url     : https://prove2.me/submissions/9c4f8ffe-c276-4f36-894e-6f964f7cb033

import Mathlib
import Definitions.hex_f8.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LocalModelsSplitCofinite
import Definitions.hex_fd.hex_e3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensAtGoodOf
import Theorems.hex_58.hex_69.Thm_PI_UnitaryGroupMassFormula_CntFormula_gaPlus_herm
import Theorems.hex_6d.hex_77.Thm_PI_UnitaryGroupMassFormula_CntFormula_tuple_short


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal IsDedekindDomain
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.UnitaryGroupMassFormula.CntFormula
theorem _root_.solution (h : LocDens) (D : Formalism.BasicNotions.D7) (δ : ∀ p : PlF D, (D.s.atP p).Fp)
    (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (hA : ∀ p, Agree δ M p) (L : LocSp D M)
    (u u' : D.what₂.Word) (ϖ : ∀ p : PlF D, 𝒪[(D.s.atP p).Fp]) (hϖ : ∀ p, Irreducible (ϖ p))
    (Z : MatZ D) (p : PlF D) (hG : GoodAt L δ (Tn u) (Tn u') Z p) :
    ∃ η : ℝ, (η = 1 ∨ η = -1) ∧
      densP L δ ϖ (Tn u) (Tn u') Z p =
        Formalism.L2.SG.DensExact.densProd (Nat.card 𝓀[(D.s.atP p).Fp]) η D.R.r (2 * (D.R.rS + 1)) 0 := by
  obtain ⟨hs, hSD, hI, hdet⟩ := hG
  have hl : IsNonarchimedeanLocalField (D.s.atP p).Fp := (D.s.atP p).lf
  have hc : CharZero (D.s.atP p).Fp := (D.s.atP p).char0
  have hcard : Fintype.card (Fin (D.R.rS + 1) ⊕ Fin (D.R.rS + 1)) = 2 * (D.R.rS + 1) := by
    rw [Fintype.card_sum, Fintype.card_fin]; ring
  have hr : Module.finrank (D.s.atP p).Ep (L.V p) = D.R.r := L.rank p
  have hm : Fintype.card (Fin (D.R.rS + 1) ⊕ Fin (D.R.rS + 1)) ≤ Module.finrank (D.s.atP p).Ep (L.V p) := by
    rw [hcard, hr]; have := tuple_short D; omega
  have hh := gaPlus_herm D δ M p (hA p) hs u u' Z
  obtain ⟨η, hη, he⟩ := h (D.s.atP p).Fp (D.s.atP p).Ep (M p) hl hc (L.V p) (L.H p) (lattice₂ L p (VS D).L0) hSD
    (ϖ p) (hϖ p) (Fin (D.R.rS + 1) ⊕ Fin (D.R.rS + 1)) (GaPlus M δ p (Tn u) (Tn u') Z) hI hh
    hdet hm
  refine ⟨η, hη, ?_⟩
  rw [hr, hcard] at he
  exact he
end PI.UnitaryGroupMassFormula.CntFormula
