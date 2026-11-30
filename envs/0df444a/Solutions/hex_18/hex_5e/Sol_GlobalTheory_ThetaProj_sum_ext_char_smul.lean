-- Prove2me | solution 1 for GlobalTheory.ThetaProj.sum_ext_char_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:35:50.476075+00:00
-- url     : https://prove2.me/submissions/dfff1133-5526-4d20-918b-05d6e7b89b64

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_e8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_OrthogonalFreeOfPerfectAltZmod
import Definitions.hex_21.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSysFFMemFinitePerpProj
import Theorems.hex_32.hex_c4.Thm_GlobalTheory_ThetaProj_sum_char_smul
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open GlobalTheory GlobalTheory.ThetaProj
namespace GlobalTheory.ThetaProj
theorem _root_.solution {o M A T : Type} [CommRing o] [IsDomain o] [AddCommGroup M] [Module o M]
    [AddCommGroup A] [AddCommGroup T] [Finite A] [Finite T] {N : ℕ} [NeZero N]
    (i : A →+ T) (p : T →+ A) (hp : ∀ a, p (i a) = a)
    (χ : AddChar (ZMod N) o) (hχ : ∀ a, χ a = 1 → a = 0) (ρ : T → M)
    (hρ : ∀ a u, (∀ ψ : T →+ ZMod N, ψ u = 0) → ρ (i a + u) = ρ (i a)) (c' : A →+ ZMod N) :
    Nat.card T = Nat.card A * Nat.card p.ker ∧
    ∑ᶠ c ∈ {c : T →+ ZMod N | c.comp i = c'}, ∑ᶠ t, χ (-c t) • ρ t
      = (Nat.card p.ker : o) • ∑ᶠ a, χ (-c' a) • ρ (i a) := by
  let q : T →+ p.ker := (AddMonoidHom.id T - i.comp p).codRestrict p.ker fun t => by
    simp [AddMonoidHom.mem_ker, hp]
  have hq : ∀ t, (q t : T) = t - i (p t) := fun t => rfl
  have hqu : ∀ u : p.ker, q u = u := fun u => Subtype.ext (by
    rw [hq, (AddMonoidHom.mem_ker).mp u.2, map_zero, sub_zero])
  have hqi : ∀ a, q (i a) = 0 := fun a => Subtype.ext (by rw [hq, hp, sub_self]; rfl)
  let e : A × p.ker ≃ T :=
    { toFun := fun x => i x.1 + x.2
      invFun := fun t => (p t, q t)
      left_inv := fun x => by
        simp [hp, hqu, hqi, (AddMonoidHom.mem_ker).mp x.2.2]
      right_inv := fun t => by simp [hq] }
  have he : ∀ a (u : p.ker), e (a, u) = i a + u := fun _ _ => rfl
  refine ⟨by rw [← Nat.card_prod, Nat.card_congr e], ?_⟩
  have := Fintype.ofFinite A
  have := Fintype.ofFinite T
  have := Fintype.ofFinite p.ker
  have : Finite (p.ker →+ ZMod N) := DFunLike.finite _
  have := Fintype.ofFinite (p.ker →+ ZMod N)
  have hinj : Function.Injective fun ψ : p.ker →+ ZMod N => c'.comp p + ψ.comp q := by
    intro ψ ψ' h
    ext u
    have := DFunLike.congr_fun (add_left_cancel h) (u : T)
    simpa [hqu] using this
  have hs : {c : T →+ ZMod N | c.comp i = c'}
      = Set.range fun ψ : p.ker →+ ZMod N => c'.comp p + ψ.comp q := by
    ext c
    constructor
    · rintro rfl
      refine ⟨c.comp p.ker.subtype, ?_⟩
      ext t
      simp [hq]
    · rintro ⟨ψ, rfl⟩
      ext a
      simp [hp, hqi]
  rw [hs, finsum_mem_range hinj]
  simp_rw [finsum_eq_sum_of_fintype, ← e.sum_comp, Fintype.sum_prod_type, he]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := sum_char_smul χ hχ (fun u : p.ker => ρ (i a + u)) fun u hu => by
    have := hρ a u fun ψ => hu (ψ.comp p.ker.subtype)
    simpa using this
  simp only [ZeroMemClass.coe_zero, add_zero] at this
  rw [smul_comm, Nat.card_eq_fintype_card, ← this, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [smul_smul, ← AddChar.map_add_eq_mul]
  simp [hp, hqu, hqi, (AddMonoidHom.mem_ker).mp u.2, add_comm]
end GlobalTheory.ThetaProj
