-- Prove2me | solution 1 for Formalism.L2.G.Cmp.finClasses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:17:39.556262+00:00
-- url     : https://prove2.me/submissions/55b3d73c-2018-4bc2-9a14-c1a12265b0b3

import Definitions.hex_fc.hex_8a.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsMain
import Definitions.hex_dd.hex_01.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsGat
import Theorems.hex_67.hex_17.Thm_Formalism_L2_G_Cmp_clsC_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG Formalism.MainNotions.G
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
attribute [local irreducible] Formalism.L2.G.repP
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {gp : Fin 2 → ℕ}
    {ι' : Type} [Fintype ι'] {hc : ι' → HCParam R} {C : ColumnChain R ι' hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V}
    {L : ColLevel R F E sp gp C A clsLat} {p nV n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W]
    [IsDiscreteValuationRing W] [Field Qq] [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf]
    [Algebra O Kf] {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O} {m : ℕ}
    (hS : HidaSetting p n' W Qq O Kf ι σ j w) (r : ℕ)
    (lam0 : Fin nV → Fin n' → Fin (m + 1) → ℤ) (dom : ∀ v, IsDominant (lam0 v)) (hk : m + 1 = R.k)
    (I : LocId L p nV W Qq) (ψ : Formalism.L2.Herm.awayFrom₂ L p →* Oˣ) (e : ℕ) (hdet : IsUnit sp.gram0.det) (hH : HypAtP I)
include hH hdet
namespace Formalism.L2.G.Cmp
theorem _root_.solution : (gatOfLevelP L hS nV r lam0 dom hk I ψ e).FinClasses := by
  intro i
  have := finite_classSet_U L
  let f : {Lt : (gatOfLevelP L hS nV r lam0 dom hk I ψ e).P.Tup //
      (gatOfLevelP L hS nV r lam0 dom hk I ψ e).P.IsLatTup Lt} → ClassSet (HA sp) (KA L) :=
    fun Lt => clsC I hdet hk i Lt.1
  let s : Set.range f → (gatOfLevelP L hS nV r lam0 dom hk I ψ e).P.Tup := fun c => (Classical.choose c.2).1
  have hs : ∀ c : Set.range f, f (Classical.choose c.2) = c.1 := fun c => Classical.choose_spec c.2
  refine ⟨(Set.finite_range s).toFinset, ?_, ?_⟩
  · intro L0 hL0
    obtain ⟨c, rfl⟩ := (Set.Finite.mem_toFinset _).1 hL0
    exact (Classical.choose c.2).2
  · intro Lt hLt
    let c : Set.range f := ⟨f ⟨Lt, hLt⟩, Set.mem_range_self _⟩
    refine ⟨s c, (Set.Finite.mem_toFinset _).2 ⟨c, rfl⟩, ?_⟩
    exact ((clsC_iff hS r lam0 dom hk I ψ e hdet hH i i (s c) Lt (Classical.choose c.2).2 hLt).1 (hs c)).2
end Formalism.L2.G.Cmp
