-- Prove2me | solution 1 for Formalism.IndefR.CxPass.In.majorant_at_base_eq_scaled_inner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:55:39.399604+00:00
-- url     : https://prove2.me/submissions/e1799518-0836-4745-baf7-ff2edfba7eeb

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_50.hex_4e.Def_Formalism_BranchSandwichDivisors_StatementL
import Definitions.hex_ae.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassMet
import Theorems.hex_e9.hex_4f.Thm_P2M_Formalism_IndefR_CxPass_In_gramE_unit__133b4e8278a9
import Theorems.hex_68.hex_69.Thm_Formalism_L2_DIV_rowXE_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.IndefR.CxPass.In
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
  (I : In K G Pl0 T m)
namespace Formalism.IndefR.CxPass.In
theorem _root_.solution {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A) {fc : DefSub A → DefFace Bs} (cr : Crd A fc)
    (b : Bool) (hW : (lv (fc X.zs) b).WF) (h2 : Function.Injective (X.iC cr b Bs.μ0)) (hn : 0 < X.nP b) (hκ : ∀ v, 0 < X.κ v)
    (hlam : ∀ j p v, 0 < X.lam j Bs.μ0 p v) (x y : Fin ((lv (fc X.zs) b).dQ Bs.μ0) → K) :
    Formalism.HermitianLatticesTheory.majAt (Pi.basisFun K _) (X.XE cr b) Bs.v0 x y =
      (((X.nP b)⁻¹ : ℝ) : ℂ) * ⟪X.iC cr b Bs.μ0 (cpt Bs.v0.embedding x), X.iC cr b Bs.μ0 (cpt Bs.v0.embedding y)⟫_ℂ := by
  have hX : X.XE cr b Bs.v0 = frameOf (X.gramE cr b) :=
    (rowXE_spec (Df := lv (fc X.zs) b) hW _ (gramE_unit' X cr b h2 hn) X.κ hκ (fun j p v => X.lam j Bs.μ0 p v)
      (fun j p v => hlam j p v)).2.1
  rw [majAt_gram_smul (X.XE cr b) Bs.v0 (fun i => X.iC cr b Bs.μ0 (Pi.single i 1))
    (li_of_lin_injective (by rw [lin_basis]; exact h2)) _ (inv_pos.mpr hn) hX, lin_basis]
end Formalism.IndefR.CxPass.In
