-- Prove2me | solution 1 for GlobalTheory.TrMultTransport.exists_levelOff_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T16:12:17.386937+00:00
-- url     : https://prove2.me/submissions/605a3e33-a829-4aa4-87de-e728320971ba

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_27.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicUnitaryClosureLocalComponentsOpen
import Definitions.hex_2a.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportPureTensorsProductMeasureFiniteAdelic
import Theorems.hex_89.hex_3c.Thm_GlobalTheory_AdelicU_isCompact_levelOff
import Theorems.hex_6f.hex_ef.Thm_GlobalTheory_AdelicU_mem_levelOff
import Theorems.hex_3e.hex_0c.Thm_GlobalTheory_PlaceGen_levelOff_anti


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TrMultTransport
open GlobalTheory.AdelicU GlobalTheory.PlaceGen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (L : Submodule (𝓞 E) (Fin n → E))
namespace GlobalTheory.TrMultTransport
theorem _root_.solution [Submodule.IsLattice E L] (N : Set (GAd σ J)) (hN : IsOpen N)
    (h1 : (1 : GAd σ J) ∈ N) : ∃ S, (levelOff σ J L S : Set (GAd σ J)) ⊆ N := by
  classical
  by_contra hcon
  push_neg at hcon
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun S : Finset (HeightOneSpectrum (𝓞 F)) => (levelOff σ J L S : Set (GAd σ J)) \ N)
    (fun S S' => ⟨S ∪ S', Set.diff_subset_diff_left (levelOff_anti σ J L Finset.subset_union_left),
      Set.diff_subset_diff_left (levelOff_anti σ J L Finset.subset_union_right)⟩)
    (fun S => Set.diff_nonempty.2 (hcon S))
    (fun S => (isCompact_levelOff σ J L S).diff hN)
    (fun S => ((isCompact_levelOff σ J L S).diff hN).isClosed)
  rw [Set.mem_iInter] at hg
  have e : g = 1 := GAd_ext σ J
    (fun w => by rw [mem_finPts_iff_forall.1 (mem_levelOff.1 (hg ∅).1).1 w, map_one])
    fun v => by rw [(mem_levelOff.1 (hg {v}).1).2.1 v (Finset.mem_singleton_self v), map_one]
  exact (hg ∅).2 (e ▸ h1)
end GlobalTheory.TrMultTransport
