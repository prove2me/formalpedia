-- Prove2me | solution 1 for GlobalTheory.KFormsCmp.act_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:23:38.643481+00:00
-- url     : https://prove2.me/submissions/1a4b4948-63aa-4604-b6e3-cc41f04169ab

import Mathlib
import Definitions.hex_69.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_WeightedChainData
import Definitions.hex_a8.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_AmbientLatticeAvoidance
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_49.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DecorationLiftStdLatticeReductionStatement
import Definitions.hex_8d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralGlReductionModPrimeStatement
import Definitions.hex_43.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDecorationExtensionAtPrimesStatement
import Definitions.hex_a4.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReductionStatement
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharMulInvEqOneStatement
import Definitions.hex_7f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOneStatement
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaQuotientCharMulInvEqOneStatement
import Definitions.hex_76.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralDivUniformizerOfRedZeroStatement
import Definitions.hex_50.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDivLatticeQuotient
import Definitions.hex_2e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaSupportInDivLattice
import Definitions.hex_34.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumSupportDivLatticeInterior
import Definitions.hex_aa.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeInterior
import Definitions.hex_cd.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumSupportDivLatticeFinal
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
import Definitions.hex_80.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StabCardOfStabTie
import Theorems.hex_d2.hex_ed.Thm_GlobalTheory_KFormsCmp_fr_spec
import Theorems.hex_c9.hex_12.Thm_GlobalTheory_KFormsCmp_glint_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.WeightedChainData
noncomputable section
open GlobalTheory GlobalTheory.KFormsCmp
variable {D : D7} {u : D.what₂.Word} {μ : D.what₂.Tup} (T : ChainData D u μ)
variable {T}
namespace GlobalTheory.KFormsCmp
theorem _root_.solution {i : ℕ} {a a' : APt T i} {p p' : T.Lab i} (h : Over T i a p) (h' : Over T i a' p')
    (γ : UF T.X.E (D.R.N i)) (g : GLG T.X.E (D.R.N i) T.Pr.vGs)
    (c : GLQ T.X.E (D.R.N i) (QE T.sel (T.xi : Chr T.X.F T.X.E T.X.K))) (κ : T.SB → T.AutX i)
    (hκ : ∀ P, p'.2.1.fr P = γ.1 * p.2.1.fr P * κ P) :
    a'.1 = ((γ, g, c) : UF T.X.E (D.R.N i) × GLG T.X.E (D.R.N i) T.Pr.vGs ×
        GLQ T.X.E (D.R.N i) (QE T.sel (T.xi : Chr T.X.F T.X.E T.X.K))) • a.1 ↔
      p'.2.1.deco = (γ, (1 : GLG T.X.E (D.R.N i) ∅)) • p.2.1.deco ∧
      (∀ w : T.Pr.vGs, ∀ x ∈ stdAt T.X.E (D.R.N i) w.1, redV w.1 x = (g w).1.mulVec (redV w.1 (κ (inG T w) x))) ∧
      ∀ P, κ (inQ T P) = ((c P)⁻¹).1 := by
  constructor
  · intro e
    have e1 : a'.1.deco.1 = a.1.deco.1.act γ.1 g := congrArg (fun q => (DecoF.deco q).1) e
    have e2 : ∀ P, a'.1.fr P = γ.1 * a.1.fr P * ((c P)⁻¹).1 := fun P => congrArg (fun q => DecoF.fr q P) e
    have hN : p'.2.1.deco.1.N = gmap γ.1 p.2.1.deco.1.N := by rw [h'.lat, h.lat, e1]; rfl
    refine ⟨Subtype.ext (Deco.ext hN ?_ ?_), fun w x hx => ?_, fun P => ?_⟩
    · rw [h'.fT, e1]
      show _ = fun P x => p.2.1.deco.1.f P (γ.1.symm x)
      rw [h.fT]
      rfl
    · funext w
      exact absurd w.2 (Finset.notMem_empty _)
    · rw [← h'.frG w x hx, e1, hκ]
      show (g w).1.mulVec (a.1.deco.1.be w (γ.1.symm (γ.1 (p.2.1.fr (inG T w) (κ (inG T w) x))))) = _
      rw [LinearEquiv.symm_apply_apply, h.frG w (κ (inG T w) x) ((glint_of hN (hκ (inG T w)) x).2 hx)]
    · have := hκ (inQ T P)
      rw [h'.frQ, h.frQ, e2] at this
      exact (mul_left_cancel this).symm
  · rintro ⟨e, hG, hQ⟩
    have hN : p'.2.1.deco.1.N = gmap γ.1 p.2.1.deco.1.N := by rw [e]; rfl
    have hN' : a'.1.deco.1.N = gmap γ.1 a.1.deco.1.N := by rw [← h'.lat, ← h.lat, hN]
    refine Subtype.ext (Prod.ext (Subtype.ext (Deco.ext hN' ?_ ?_)) ?_)
    · show a'.1.deco.1.f = fun P x => a.1.deco.1.f P (γ.1.symm x)
      rw [← h'.fT, ← h.fT, e]
      rfl
    · funext w y
      show a'.1.deco.1.be w y = (g w).1.mulVec (a.1.deco.1.be w (γ.1.symm y))
      by_cases hy : y ∈ a'.1.deco.1.at w.1
      · obtain ⟨x, rfl⟩ := (p'.2.1.fr (inG T w)).surjective y
        have hx : x ∈ stdAt T.X.E (D.R.N i) w.1 := by
          rw [← fr_spec p'.2.1 (inG T w) x, h'.lat]
          exact hy
        rw [h'.frG w x hx, hκ]
        show _ = (g w).1.mulVec (a.1.deco.1.be w (γ.1.symm (γ.1 (p.2.1.fr (inG T w) (κ (inG T w) x)))))
        rw [LinearEquiv.symm_apply_apply, h.frG w (κ (inG T w) x) ((glint_of hN (hκ (inG T w)) x).2 hx)]
        exact hG w x hx
      · rw [a'.1.deco.2.be_off w y hy, a.1.deco.2.be_off w _ fun hh => hy (by
          show y ∈ localization₂ w.1.asIdeal a'.1.deco.1.N
          rw [hN', mem_localization_gmap]
          exact hh), Matrix.mulVec_zero]
    · funext P
      show a'.1.fr P = γ.1 * a.1.fr P * ((c P)⁻¹).1
      rw [← h'.frQ, ← h.frQ, hκ, hQ]
end GlobalTheory.KFormsCmp
