-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FKum.kum_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T12:21:06.335058+00:00
-- url     : https://prove2.me/submissions/d225bc51-6152-4cfd-9c5e-49edc70a4700

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_01.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRoot
import Theorems.hex_f0.hex_67.Thm_GlobalTheory_CompanionTheory_FKum_chain_valP
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FKum
variable {l : ℕ} [Fact l.Prime]
variable {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {M : Model l K} {C : Type 1} [Category.{0} C]
variable {D : LineData M.X} {D' : LineData (gb M)} {π : D'.Y ⟶ D.Y} {G : C ⥤ El M.P}
namespace GlobalTheory.CompanionTheory.FKum
theorem _root_.solution (H : RIn l) (r : Roots l) (G : C ⥤ El M.P) (n : ℕ)
    (z : Cn (probe H r (G ⋙ CategoryOfElements.π _) n).L 2) (p' : ∀ c, SU (Ao G c) ⟶ D'.Y)
    (hf : ∀ c, p' c ≫ D'.f = geomPt M (Ao G c) (G.obj c).2) (ω : ∀ (c c' : C), (c ⟶ c') → ((Ao G c').A)ˣ)
    (hfh : ∀ {c c' : C} (φ : c ⟶ c'), (sg G φ ≫ p' c) ≫ D'.f = p' c' ≫ D'.f)
    (hr : ∀ {c c' : C} (φ : c ⟶ c'), tuU (Ao G c') (ω c c' φ) ^ l ^ n = D'.u (sg G φ ≫ p' c) (p' c') (hfh φ))
    (hz : ∀ s : ComposableArrows C 2, IsPow ((probe H r (G ⋙ CategoryOfElements.π _) n).ζ (s.obj (Fin.last 2))) (z s)
      (tuP H r G n (s.obj (Fin.last 2)) (chU G (s.map' 1 2) (ω _ _ (s.map' 0 1)) (ω _ _ (s.map' 1 2)) (ω _ _ (s.map' 0 2)))).val) :
    Nonempty (IsKumCoc (pts H r M G n) D' z) :=
  ⟨{ p := p'
     hp := hf
     r := fun {c c'} φ => tuP H r G n c' (ω c c' φ)
     hr := fun φ => hr φ
     hz := fun s => by
       rw [chain_valP]
       exact hz s }⟩
end GlobalTheory.CompanionTheory.FKum
