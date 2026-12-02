-- Prove2me | solution 1 for UpperTheory.Gal.KunnethLefschetz.dual_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:39:52.402716+00:00
-- url     : https://prove2.me/submissions/d14c5f2c-11f2-4895-98b0-584fbc7bae79

import Definitions.hex_ff.hex_7d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_BasisOne
import Definitions.hex_a2.hex_7d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtProps
import Definitions.hex_da.hex_a3.Def_Development_EtaleCohomology_EtaleTrace_FrobTraceOf
import Definitions.hex_e9.hex_d8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_ProjectiveBaseChange_AdicTopOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.EtaleTrace CrystallineSemistableComparison ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped TensorProduct DirectSum
open UpperTheory UpperTheory.Gal UpperTheory.Gal.KunnethLefschetz
variable (h1 : ProjBC) (h2 : SumCl) (h5 : SumHl) (h6 : PiBC) (hQ : QDual) (hS : InSum)
  {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
include h1 h2 hQ
namespace UpperTheory.Gal.KunnethLefschetz
theorem _root_.solution (M : Model l K) (hM : M.Good) (d : ℕ) (hc : M.Conn d) {r : ℕ} {Y : Fin r → Scheme.{0}}
    (j : ∀ s, Y s ⟶ GlobalTheory.Et.geom (PadicAlgCl l) M.q) (hj : IsSum j) (hY : ∀ s, IsIntegral (Y s)) (s : Fin r) : Dual l d (Y s) := by
  have hp : IsProjOver (pullback.snd M.q (Spec.map (CommRingCat.ofHom (algebraMap K (PadicAlgCl l))))) :=
    h1.1 _ _ _ _ (h1.1 _ _ _ _ hM.1)
  have := h1.2 _ _ hp
  have := h2 j hj s
  have := hj.1 s
  have := hc.2
  have hs : SmoothOfRelativeDimension d (pullback.snd M.q (Spec.map (CommRingCat.ofHom (algebraMap K (PadicAlgCl l))))) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange d).of_isPullback (IsPullback.of_hasPullback _ _) hc.2
  refine hQ l (PadicAlgCl l) (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero) d
    (j s ≫ pullback.snd M.q (Spec.map (CommRingCat.ofHom (algebraMap K (PadicAlgCl l))))) ⟨inferInstance, ?_⟩ ?_ (hY s)
  · have h : SmoothOfRelativeDimension (0 + d)
        (j s ≫ pullback.snd M.q (Spec.map (CommRingCat.ofHom (algebraMap K (PadicAlgCl l))))) := inferInstance
    rwa [Nat.zero_add] at h
  · obtain ⟨N, i, hi, e⟩ := hp
    exact ⟨N, j s ≫ i, inferInstance, by rw [Category.assoc]; exact congrArg (j s ≫ ·) e⟩
end UpperTheory.Gal.KunnethLefschetz
