-- Prove2me | solution 1 for Formalism.L2.DIV.bc_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T11:17:01.201057+00:00
-- url     : https://prove2.me/submissions/cd86b6aa-ba15-4cba-9e6d-a154c3733503

import Definitions.hex_d0.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefModX
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
import Theorems.hex_cd.hex_9e.Thm_Formalism_L2_DIV_bc_polOfVV_comap
import Theorems.hex_96.hex_16.Thm_P2M_Formalism_L2_DIV_usage___3b7b58dbe0d2
import Theorems.hex_e5.hex_c5.Thm_Formalism_L2_DIV_bc_bcLat_lattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
variable {K' : Type} [Field K'] [NumberField K'] (j : K →+* K')
namespace Formalism.L2.DIV
theorem _root_.solution (hbc : NabDelBaseChange) (hle : NabLeVV) (htl : TauLatLattice) (lam : ι → DomWeight n)
    (M : ι → Submodule (𝓞 K) (Fin n → K)) (hM : ∀ τ, Submodule.IsLattice K (M τ)) :
    polOfVV lam (nabK lam fun τ => bcLat j (M τ)) = bcPol j (polOfVV lam (nabK lam M)) ∧
    polOfVV lam (delK lam fun τ => bcLat j (M τ)) = bcPol j (polOfVV lam (delK lam M)) := by
  have hM' : ∀ τ, Submodule.IsLattice K' (bcLat j (M τ)) := fun τ => bc_bcLat_lattice j htl (M τ) (hM τ)
  obtain ⟨h1, h2⟩ := hbc K K' j ι n lam M hM
  unfold nabK delK
  rw [bc_polOfVV_comap lam _ (hle K' ι n lam _ hM'), bc_polOfVV_comap lam _ (hle K ι n lam M hM),
    bc_polOfVV_comap lam _ (fun F hF => hle K' ι n lam _ hM' F (usage₁₁ lam _ hF)),
    bc_polOfVV_comap lam _ (fun F hF => hle K ι n lam M hM F (usage₁₁ lam _ hF))]
  exact ⟨h1.symm, h2.symm⟩
end Formalism.L2.DIV
