-- Prove2me | Definitions.hex_fc.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_MajIter
-- name    : Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_MajIter
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T16:42:48.562072+00:00
-- url     : https://prove2.me/theorems/fcc06299-badb-58a3-9f2c-b863a207cfa7
-- title:
--   Maj Iter
-- statement:
--   Definitions and structural lemmas for Maj Iter, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RealSeparation/MajIter.lean

import Definitions.hex_72.hex_70.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_UnfDefs
import Definitions.hex_78.hex_cd.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_BesPerSt
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Eqv MeasureTheory
  IsDedekindDomain NumberField
namespace Formalism.IndefR.Mi
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def MajIter (D : D7) : Prop :=
  ∀ (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle)
    (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)), IsWeilDatumO ψ S T χS χT om →
    ∀ θ : InfFam D, IsInfFam θ → Nonempty D.what₂.Tau →
    ∀ (ρ : ℕ) (C C' : Matrix (Fin T.rank) (Fin ρ) D.host.E) (T0 : HSp D)
      (B0 : Matrix (Fin T.rank) (Fin T0.rank) D.host.E), IsQuotFrame T C C' T0 B0 →
    ∀ (CS CS' : Matrix (Fin S.rank) (Fin ρ) D.host.E) (S0 : HSp D) (BS : Matrix (Fin S.rank) (Fin S0.rank) D.host.E),
      IsQuotFrame S CS CS' S0 BS →
    ∀ (μ : Measure (Mx D ρ S.rank)) (𝓕 : Set (Mx D ρ S.rank)), μ.IsAddHaarMeasure →
      IsAddFundamentalDomain (ratMx D ρ S.rank) 𝓕 μ →
    ∀ (μS : Measure (Mx D T0.rank ρ)) (𝓕S : Set (Mx D T0.rank ρ)), μS.IsAddHaarMeasure →
      IsAddFundamentalDomain (ratMx D T0.rank ρ) 𝓕S μS →
    ∀ f, IsThetaFunO ψ S T f → ∀ (K : Set (GA D S)) (K' : Set (GA D T)), IsCompact K → IsCompact K' →
      ∃ (N : ℕ) (c : ℝ), ∀ k ∈ K, ∀ k' ∈ K', ∀ a ∈ GinfC S, ∀ b' ∈ GinfC T,
        Summable (fun q : Matrix (Fin ρ) (Fin S.rank) D.host.E × Matrix (Fin T0.rank) (Fin ρ) D.host.E =>
          ‖RedS ψ S T0 CS μS 𝓕S (fun x0 => Red ψ S T C μ 𝓕 (om (a * k, b' * k') f)
            (embI S T C' (q.1.map (incA D)) + embI S T B0 x0)) (embP S T0 CS' (q.2.map (incA D)))‖) ∧
        ∑' q : Matrix (Fin ρ) (Fin S.rank) D.host.E × Matrix (Fin T0.rank) (Fin ρ) D.host.E,
          ‖RedS ψ S T0 CS μS 𝓕S (fun x0 => Red ψ S T C μ 𝓕 (om (a * k, b' * k') f)
            (embI S T C' (q.1.map (incA D)) + embI S T B0 x0)) (embP S T0 CS' (q.2.map (incA D)))‖ ≤
          c * (normInf θ S a * normInf θ T b') ^ N
end Formalism.IndefR.Mi
end


