-- Prove2me | Definitions.hex_01.hex_02.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_InvRes
-- name    : ReciprocityTheory_ClassFieldTheory_LocalClassField_InvRes
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T15:28:22.242342+00:00
-- url     : https://prove2.me/theorems/0102c3e0-3df4-5b07-ac19-db25882f0ef7
-- title:
--   Inv Res
-- statement:
--   Definitions and structural lemmas for Inv Res, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/InvRes.lean

import Mathlib
import Definitions.hex_ad.hex_83.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsIntEKMulVbar
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_cb.hex_4d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_InflationH2InjectiveOfSameRamification
import Theorems.hex_c4.hex_6e.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Kur_le_Kur

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K L}
noncomputable def trivPull {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G'] (φ : G' →* G)
    (hφ : Continuous φ) (A : Type) [AddCommGroup A] : Pair (trivRep G A) (trivRep G' A) where
  φ := φ
  u := LinearMap.id
  φ_cont := hφ
  u_cont := continuous_of_discreteTopology
  equiv _ _ := rfl
theorem resGK_mem_subG_Kur (hK : FiniteDimensional ℚ_[p] K) (hL : FiniteDimensional ℚ_[p] L) (h : K ≤ L)
    (σ : GK p L) (hσ : σ ∈ subG p L (MaximalUnramifiedExtension p L)) : resGK h σ ∈ subG p K (MaximalUnramifiedExtension p K) :=
  fun x hx => hσ x (Kur_le_Kur L hK hL h hx)
noncomputable def invMap {R : Type} [CommRing R] {G G' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group G']
    [TopologicalSpace G'] [IsTopologicalGroup G'] {M : TRep R G} {M' : TRep R G'} (Q : Pair M M') (N : Subgroup G)
    [N.Normal] (N' : Subgroup G') [N'.Normal] (hN : ∀ g ∈ N', Q.φ g ∈ N) :
    Pair (InflationRestrictionInvariants.invQ M N) (InflationRestrictionInvariants.invQ M' N') where
  φ := QuotientGroup.map N' N Q.φ hN
  u :=
    { toFun := fun x => ⟨Q.u x.1, fun g => by
        have h1 : M.rho (Q.φ g.1) x.1 = x.1 := x.2 ⟨Q.φ g.1, hN g.1 g.2⟩
        show M'.rho g.1 (Q.u x.1) = Q.u x.1
        rw [← Q.equiv, h1]⟩
      map_add' := fun x y => Subtype.ext (map_add Q.u x.1 y.1)
      map_smul' := fun r x => Subtype.ext (map_smul Q.u r x.1) }
  φ_cont := (QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff).2
    (continuous_quot_mk.comp Q.φ_cont)
  u_cont := Continuous.subtype_mk (Q.u_cont.comp continuous_subtype_val) _
  equiv g m := by
    induction g using QuotientGroup.induction_on with
    | H σ => exact Subtype.ext (Q.equiv σ m.1)
noncomputable def urRes (hK : FiniteDimensional ℚ_[p] K) (hL : FiniteDimensional ℚ_[p] L) (h : K ≤ L) :
    Pair (urT p K) (urT p L) :=
  invMap (resPair h) (subG p K (MaximalUnramifiedExtension p K)) (subG p L (MaximalUnramifiedExtension p L)) (resGK_mem_subG_Kur hK hL h)
end ReciprocityTheory.DiscreteGroups.LocalClassField


