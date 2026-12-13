-- Prove2me | solution 1 for KLP2012.Bridges.erlangCoefficientBounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:30:14.402686+00:00
-- url     : https://prove2.me/submissions/6b4307cb-4640-4158-b0bd-68004db0e807

import Mathlib
open Set
noncomputable section
set_option autoImplicit false

private theorem mul_box {a b l r s t : ℝ}
    (ha : a ∈ Icc l r) (hb : b ∈ Icc s t) (hl : 0 ≤ l) (hs : 0 ≤ s) :
    a*b ∈ Icc (l*s) (r*t) :=
  ⟨mul_le_mul ha.1 hb.1 hs (hl.trans ha.1),
   mul_le_mul ha.2 hb.2 (hs.trans hb.1) (hl.trans (ha.1.trans ha.2))⟩

private theorem div_box {a b l r s t : ℝ}
    (ha : a ∈ Icc l r) (hb : b ∈ Icc s t) (hl : 0 ≤ l) (hs : 0 < s) :
    a/b ∈ Icc (l/t) (r/s) := by
  have hp : 0 < b := hs.trans_le hb.1
  exact ⟨div_le_div₀ (hl.trans ha.1) ha.1 hp hb.2,
    div_le_div₀ (hl.trans (ha.1.trans ha.2)) ha.2 hs hb.1⟩

theorem solution (a b p α β φ : ℝ)
    (ha : a ∈ Icc ((-18674771/12500000:ℝ) : ℝ) (-74699083/50000000:ℝ))
    (hb : b ∈ Icc ((-6625987/100000000:ℝ) : ℝ) (-1325197/20000000:ℝ))
    (hp : p ∈ Icc ((4887239/100000000:ℝ) : ℝ) (4887241/100000000:ℝ))
    (hα : α ∈ Icc ((-24841213/12500000:ℝ) : ℝ) (-99364851/50000000:ℝ))
    (hβ : β ∈ Icc ((-99649/20000000:ℝ) : ℝ) (-498243/100000000:ℝ))
    (hφ : φ ∈ Icc ((6312113973/50000000:ℝ) : ℝ) (12624227949/100000000:ℝ))
    :
    ((1+a)^2*a^2/((2067/100:ℝ)*(b-a)*(p-a))) ∈ Icc 0.0119619 0.0119621 ∧
    ((1+b)^2*b^2/((2067/100:ℝ)*(b-a)*(p-b))) ≤ (0.0011267:ℝ) ∧
    ((1+p)^2*p^2/((2067/100:ℝ)*(p-a)*(p-b))) ∈ Icc 0.0007156 0.0007158 ∧
    (2059/100:ℝ)*(1+α)^2/((8/100:ℝ)*(β-α)*φ) ∈ Icc 0 1.00251 ∧
    (1.01823:ℝ) ≤ (2059/100:ℝ)*(1+β)^2/((8/100:ℝ)*(β-α)*φ) := by
  have HaM : (-1-a) ∈ Icc ((24699083/50000000:ℝ):ℝ) (6174771/12500000:ℝ) := by
    exact ⟨by linarith only [ha.1,ha.2],by linarith only [ha.1,ha.2]⟩
  have HaP : (-a) ∈ Icc ((74699083/50000000:ℝ):ℝ) (18674771/12500000:ℝ) := by
    exact ⟨by linarith only [ha.1,ha.2],by linarith only [ha.1,ha.2]⟩
  have HbM : (1+b) ∈ Icc ((93374013/100000000:ℝ):ℝ) (18674803/20000000:ℝ) := by
    exact ⟨by linarith only [hb.1,hb.2],by linarith only [hb.1,hb.2]⟩
  have HbP : (-b) ∈ Icc ((1325197/20000000:ℝ):ℝ) (6625987/100000000:ℝ) := by
    exact ⟨by linarith only [hb.1,hb.2],by linarith only [hb.1,hb.2]⟩
  have HpM : (1+p) ∈ Icc ((104887239/100000000:ℝ):ℝ) (104887241/100000000:ℝ) := by
    exact ⟨by linarith only [hp.1,hp.2],by linarith only [hp.1,hp.2]⟩
  have Hp := hp
  have Hba : (b-a) ∈ Icc ((142772179/100000000:ℝ):ℝ) (142772183/100000000:ℝ) := by
    exact ⟨by linarith only [ha.1,ha.2,hb.1,hb.2],by linarith only [ha.1,ha.2,hb.1,hb.2]⟩
  have Hpa : (p-a) ∈ Icc ((30857081/20000000:ℝ):ℝ) (154285409/100000000:ℝ) := by
    exact ⟨by linarith only [ha.1,ha.2,hp.1,hp.2],by linarith only [ha.1,ha.2,hp.1,hp.2]⟩
  have Hpb : (p-b) ∈ Icc ((1439153/12500000:ℝ):ℝ) (2878307/25000000:ℝ) := by
    exact ⟨by linarith only [hb.1,hb.2,hp.1,hp.2],by linarith only [hb.1,hb.2,hp.1,hp.2]⟩
  have Horig : ((2067/100:ℝ):ℝ) ∈ Icc (2067/100:ℝ) (2067/100:ℝ) := ⟨le_rfl,le_rfl⟩
  have HaMsq := mul_box HaM HaM (by norm_num) (by norm_num)
  have HaPsq := mul_box HaP HaP (by norm_num) (by norm_num)
  have HbMsq := mul_box HbM HbM (by norm_num) (by norm_num)
  have HbPsq := mul_box HbP HbP (by norm_num) (by norm_num)
  have HpMsq := mul_box HpM HpM (by norm_num) (by norm_num)
  have Hpsq := mul_box Hp Hp (by norm_num) (by norm_num)
  have HAN := mul_box HaMsq HaPsq (by norm_num) (by norm_num)
  have HAD0 := mul_box Horig Hba (by norm_num) (by norm_num)
  have HAD := mul_box HAD0 Hpa (by norm_num) (by norm_num)
  have HA := div_box HAN HAD (by norm_num) (by norm_num)
  have HBN := mul_box HbMsq HbPsq (by norm_num) (by norm_num)
  have HBD0 := mul_box Horig Hba (by norm_num) (by norm_num)
  have HBD := mul_box HBD0 Hpb (by norm_num) (by norm_num)
  have HB := div_box HBN HBD (by norm_num) (by norm_num)
  have HCN := mul_box HpMsq Hpsq (by norm_num) (by norm_num)
  have HCD0 := mul_box Horig Hpa (by norm_num) (by norm_num)
  have HCD := mul_box HCD0 Hpb (by norm_num) (by norm_num)
  have HC := div_box HCN HCD (by norm_num) (by norm_num)
  have HxM : (-1-α) ∈ Icc ((49364851/50000000:ℝ):ℝ) (12341213/12500000:ℝ) := by
    exact ⟨by linarith only [hα.1,hα.2],by linarith only [hα.1,hα.2]⟩
  have HyM : (1+β) ∈ Icc ((19900351/20000000:ℝ):ℝ) (99501757/100000000:ℝ) := by
    exact ⟨by linarith only [hβ.1,hβ.2],by linarith only [hβ.1,hβ.2]⟩
  have Hyx : (β-α) ∈ Icc ((198231457/100000000:ℝ):ℝ) (198231461/100000000:ℝ) := by
    exact ⟨by linarith only [hα.1,hα.2,hβ.1,hβ.2],by linarith only [hα.1,hα.2,hβ.1,hβ.2]⟩
  have Hphi := hφ
  have Hdr : ((2/25:ℝ):ℝ) ∈ Icc (2/25:ℝ) (2/25:ℝ) := ⟨le_rfl,le_rfl⟩
  have Hcap : ((2059/100:ℝ):ℝ) ∈ Icc (2059/100:ℝ) (2059/100:ℝ) := ⟨le_rfl,le_rfl⟩
  have Hdd0 := mul_box Hdr Hyx (by norm_num) (by norm_num)
  have Hdd := mul_box Hdd0 Hphi (by norm_num) (by norm_num)
  have HQsq := mul_box HxM HxM (by norm_num) (by norm_num)
  have HQN := mul_box Hcap HQsq (by norm_num) (by norm_num)
  have HQ := div_box HQN Hdd (by norm_num) (by norm_num)
  have HRsq := mul_box HyM HyM (by norm_num) (by norm_num)
  have HRN := mul_box Hcap HRsq (by norm_num) (by norm_num)
  have HR := div_box HRN Hdd (by norm_num) (by norm_num)
  have Hae : (-1-a)*(-1-a)*((-a)*(-a))=(1+a)^2*a^2 := by ring
  rw [Hae] at HA
  simp only [←pow_two,neg_sq] at HB HC
  have HeQ : (2059/100:ℝ)*((-1-α)*(-1-α))=(2059/100:ℝ)*(1+α)^2 := by ring
  rw [HeQ] at HQ
  simp only [←pow_two] at HR
  norm_num1 at HQ HR ⊢
  refine ⟨⟨?_,?_⟩,?_,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · exact le_trans (by norm_num) HA.1
  · exact HA.2.trans (by norm_num)
  · exact HB.2.trans (by norm_num)
  · exact le_trans (by norm_num) HC.1
  · exact HC.2.trans (by norm_num)
  · exact le_trans (by norm_num) HQ.1
  · exact HQ.2.trans (by norm_num)
  · exact le_trans (by norm_num) HR.1
