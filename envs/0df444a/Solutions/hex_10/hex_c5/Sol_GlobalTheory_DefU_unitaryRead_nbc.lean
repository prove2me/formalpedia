-- Prove2me | solution 1 for GlobalTheory.DefU.unitaryRead_nbc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:33:02.415122+00:00
-- url     : https://prove2.me/submissions/2d42138b-4057-4ae5-b018-fec4e97bc56b

import Mathlib
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_1e.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitAtOfIsSplitPl
import Definitions.hex_36.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivLocProdTriv
import Definitions.hex_b1.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSatAtConstOne
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Theorems.hex_69.hex_14.Thm_GlobalTheory_DefU_locPar_eq
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions
open GlobalTheory GlobalTheory.DefU
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
open Formalism.MainNotions.N GlobalTheory.DefiniteBC
attribute [local instance] host_isCMField
variable {R : Ranks} (H : Host R)
variable {H} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}
namespace GlobalTheory.DefU
theorem _root_.solution {rc : RecMap A} {emb inj loc sat sph inf}
    (hrc : ∀ w (σ σ' : LocIrr w R.nV), Nonempty (σ.ρ.Equiv σ'.ρ) → rc w R.nV σ = rc w R.nV σ')
    (hloc : ∀ (π : AU H.E R.nV) w σ σ', IsSplitPl H w → π.IsLoc w σ → π.IsLoc w σ' → σ = σ')
    (hsat : ∀ (π : AU H.E R.nV) w, ¬ IsSplitPl H w → π.Sph w → ∃ α, π.IsSat w α)
    (hwt : ∀ (π : AU H.E R.nV) τ, ∃ lam, π.HasWt τ lam) :
    UnitaryRead (nbc rc emb inj loc sat sph inf) rc := by
  intro j _ _ π
  obtain ⟨U, rfl⟩ := AU.mk_surjective π
  refine ⟨U.V, U.isAut, fun w hw σ hσ => ?_, fun w hw hs => ?_, fun τ => ?_⟩
  · have h : (AU.mk U).IsLoc w (Quotient.mk _ σ) := hσ
    exact locPar_eq (hrc w) (hloc _ w _ _ hw h.loc h)
  · obtain ⟨α, h⟩ := hsat (AU.mk U) w hw hs
    exact ⟨_, h.satVec, rfl⟩
  · obtain ⟨lam, h⟩ := hwt (AU.mk U) τ
    exact ⟨_, h.wt, rfl⟩
end GlobalTheory.DefU
