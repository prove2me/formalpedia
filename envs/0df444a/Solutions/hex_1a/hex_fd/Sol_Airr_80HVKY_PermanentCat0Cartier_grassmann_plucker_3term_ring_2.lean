-- Prove2me | solution 2 for Airr_80HVKY.PermanentCat0Cartier.grassmann_plucker_3term_ring
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:28:31.136945+00:00
-- url     : https://prove2.me/submissions/b386b2fa-0ba2-4be7-adb1-4d63c8eb3154

import Definitions.hex_fd.hex_38.Def_PermanentCat0Cartier_80HVKY
import Theorems.hex_70.hex_ce.Thm_Airr_80HVKY_PermanentCat0Cartier_CommRing_add_mul
import Theorems.hex_5a.hex_b2.Thm_Airr_80HVKY_PermanentCat0Cartier_CommRing_mul_neg
import Theorems.hex_f7.hex_77.Thm_Airr_80HVKY_PermanentCat0Cartier_CommRing_neg_add
import Theorems.hex_9a.hex_d5.Thm_Airr_80HVKY_PermanentCat0Cartier_CommRing_neg_mul
import Theorems.hex_14.hex_44.Thm_Airr_80HVKY_PermanentCat0Cartier_CommRing_neg_mul_neg
import Theorems.hex_22.hex_9f.Thm_Airr_80HVKY_PermanentCat0Cartier_CommRing_neg_neg

open Airr_80HVKY.PermanentCat0Cartier Airr_80HVKY.PermanentCat0Cartier.CommRing Airr_80HVKY PermanentCat0Cartier CommRing

theorem solution {R : Type} (K : CommRing R) {n : Nat}
    (M : Fin 2 → Fin n → R) (i j k l : Fin n) :
    let minor := fun u v => K.sub (K.mul (M 0 u) (M 1 v)) (K.mul (M 0 v) (M 1 u))
    K.add (K.sub (K.mul (minor i j) (minor k l)) (K.mul (minor i k) (minor j l)))
          (K.mul (minor i l) (minor j k)) = K.zero := by
  intro minor
  -- Abbreviate the 8 matrix entries and use pure ring cancellation of the 6 matching pairs!
  let a := M 0 i; let b := M 0 j; let c := M 0 k; let d := M 0 l
  let e := M 1 i; let f := M 1 j; let g := M 1 k; let h := M 1 l
  -- Expand minor(u,v)*minor(w,z) = (uw)*(vz) - (uz)*(vw) - (vw)*(uz) + (vz)*(uw)
  -- Each of the 3 products produces 4 monomials (12 total), forming 6 exact +/- pairs!
  have hexp : ∀ x1 y1 x2 y2 : R,
      K.mul (K.sub x1 y1) (K.sub x2 y2)
      = K.add (K.add (K.mul x1 x2) (K.neg (K.mul x1 y2)))
              (K.add (K.neg (K.mul y1 x2)) (K.mul y1 y2)) := by
    intro x1 y1 x2 y2
    unfold CommRing.sub
    rw [K.add_mul, K.mul_add, K.mul_add, K.mul_neg, K.neg_mul, K.neg_mul_neg]
  have h1 := hexp (K.mul a f) (K.mul b e) (K.mul c h) (K.mul d g)
  have h2 := hexp (K.mul a g) (K.mul c e) (K.mul b h) (K.mul d f)
  have h3 := hexp (K.mul a h) (K.mul d e) (K.mul b g) (K.mul c f)
  -- Reorder every 4-factor monomial canonically as (M0_1 * M0_2) * (M1_1 * M1_2)
  have m4 : ∀ p q r s : R, K.mul (K.mul p q) (K.mul r s) = K.mul (K.mul p r) (K.mul q s) := by
    intro p q r s
    rw [K.mul_assoc, ← K.mul_assoc q r s, K.mul_comm q r, K.mul_assoc r q s, ← K.mul_assoc]
  -- Define the 6 canonical monomials:
  let m_ac_fh := K.mul (K.mul a c) (K.mul f h)
  let m_ad_fg := K.mul (K.mul a d) (K.mul f g)
  let m_bc_eh := K.mul (K.mul b c) (K.mul e h)
  let m_bd_eg := K.mul (K.mul b d) (K.mul e g)
  let m_ab_gh := K.mul (K.mul a b) (K.mul g h)
  let m_cd_ef := K.mul (K.mul c d) (K.mul e f)
  have e1 : K.mul (minor i j) (minor k l)
          = K.add (K.add m_ac_fh (K.neg m_ad_fg)) (K.add (K.neg m_bc_eh) m_bd_eg) := by
    change K.mul (K.sub (K.mul a f) (K.mul b e)) (K.sub (K.mul c h) (K.mul d g)) = _
    rw [h1, m4 a f c h, m4 a f d g, m4 b e c h, m4 b e d g]
  have e2 : K.neg (K.mul (minor i k) (minor j l))
          = K.add (K.add (K.neg m_ab_gh) m_ad_fg) (K.add m_bc_eh (K.neg m_cd_ef)) := by
    change K.neg (K.mul (K.sub (K.mul a g) (K.mul c e)) (K.sub (K.mul b h) (K.mul d f))) = _
    rw [h2, m4 a g b h, m4 a g d f, m4 c e b h, m4 c e d f,
        K.mul_comm g f, K.mul_comm c b, K.neg_add, K.neg_add, K.neg_add, K.neg_neg, K.neg_neg]
  have e3 : K.mul (minor i l) (minor j k)
          = K.add (K.add m_ab_gh (K.neg m_ac_fh)) (K.add (K.neg m_bd_eg) m_cd_ef) := by
    change K.mul (K.sub (K.mul a h) (K.mul d e)) (K.sub (K.mul b g) (K.mul c f)) = _
    rw [h3, m4 a h b g, m4 a h c f, m4 d e b g, m4 d e c f,
        K.mul_comm h g, K.mul_comm h f, K.mul_comm d b, K.mul_comm d c]
  -- Now sum e1 + e2 + e3 = 0 by pairing each monomial with its negation!
  unfold CommRing.sub
  rw [e1, e2, e3]
  have hcancel6 : ∀ x1 x2 x3 x4 x5 x6 : R,
      K.add (K.add (K.add (K.add x1 (K.neg x2)) (K.add (K.neg x3) x4))
                   (K.add (K.add (K.neg x5) x2) (K.add x3 (K.neg x6))))
            (K.add (K.add x5 (K.neg x1)) (K.add (K.neg x4) x6)) = K.zero := by
    intro x1 x2 x3 x4 x5 x6
    have pair_mid : ∀ u v w : R, K.add (K.add u (K.neg v)) (K.add v w) = K.add u w := by
      intro u v w
      rw [K.add_assoc u (K.neg v) _, ← K.add_assoc (K.neg v) v w, K.add_comm (K.neg v) v,
          K.add_neg, K.zero_add]
    -- Collapse (x1 - x2) + (-x3 + x4) + (-x5 + x2) + (x3 - x6) = (x1 - x5) + (x4 - x6)
    have step1 : K.add (K.add (K.add x1 (K.neg x2)) (K.add (K.neg x3) x4))
                       (K.add (K.add (K.neg x5) x2) (K.add x3 (K.neg x6)))
               = K.add (K.add x1 (K.neg x5)) (K.add x4 (K.neg x6)) := by
      have pA : K.add (K.add x1 (K.neg x2)) (K.add (K.neg x5) x2) = K.add x1 (K.neg x5) := by
        rw [K.add_comm (K.neg x5) x2, pair_mid]
      have pB : K.add (K.add (K.neg x3) x4) (K.add x3 (K.neg x6)) = K.add x4 (K.neg x6) := by
        rw [K.add_comm (K.neg x3) x4, pair_mid]
      have swap4 : ∀ a b c d : R, K.add (K.add a b) (K.add c d) = K.add (K.add a c) (K.add b d) := by
        intro a b c d
        rw [K.add_assoc a b _, ← K.add_assoc b c d, K.add_comm b c, K.add_assoc c b d, ← K.add_assoc]
      rw [swap4, pA, pB]
    rw [step1]
    have swap4 : ∀ a b c d : R, K.add (K.add a b) (K.add c d) = K.add (K.add a c) (K.add b d) := by
      intro a b c d
      rw [K.add_assoc a b _, ← K.add_assoc b c d, K.add_comm b c, K.add_assoc c b d, ← K.add_assoc]
    rw [swap4]
    have z1 : K.add (K.add x1 (K.neg x5)) (K.add x5 (K.neg x1)) = K.zero := by
      rw [pair_mid, K.add_neg]
    have z2 : K.add (K.add x4 (K.neg x6)) (K.add (K.neg x4) x6) = K.zero := by
      rw [K.add_comm (K.neg x4) x6, pair_mid, K.add_neg]
    rw [z1, z2, K.zero_add]
  exact hcancel6 m_ac_fh m_ad_fg m_bc_eh m_bd_eg m_ab_gh m_cd_ef
