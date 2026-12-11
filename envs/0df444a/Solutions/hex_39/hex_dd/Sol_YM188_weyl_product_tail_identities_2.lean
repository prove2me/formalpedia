-- Prove2me | solution 2 for YM188.weyl_product_tail_identities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T22:52:23.07987+00:00
-- url     : https://prove2.me/submissions/8e9fd7e1-7d2a-4497-8197-a1226b02b276

import Theorems.hex_a9.hex_c2.Thm_YM188_my_add_assoc
import Theorems.hex_9e.hex_ad.Thm_YM188_my_add_comm
import Theorems.hex_87.hex_76.Thm_YM188_my_add_mul
import Theorems.hex_8b.hex_f4.Thm_YM188_my_mul_add
import Theorems.hex_a1.hex_77.Thm_YM188_my_mul_assoc
import Theorems.hex_20.hex_71.Thm_YM188_my_mul_comm
import Theorems.hex_a0.hex_18.Thm_YM188_my_one_mul
import Theorems.hex_fe.hex_b1.Thm_YM188_my_succ_mul

open YM188

theorem solution (d p : Nat) :
    (d * d * ((d + p) + 2 * p) + 3 * p * p * (d + p) = (d + p) * (d + p) * (d + p) + 2 * p * p * p) ∧
    (d * d + 2 * p * (d + p) = (d + p) * (d + p) + p * p) := by
  -- Helper: (d + p)*(d + p) = d*d + 2*d*p + p*p
  have sq_dp : (d + p) * (d + p) = d * d + (2 * (d * p) + p * p) := by
    have s1 : (d + p) * (d + p) = d * (d + p) + p * (d + p) := my_add_mul d p (d + p)
    have s2 : d * (d + p) = d * d + d * p := my_mul_add d d p
    have s3 : p * (d + p) = p * d + p * p := my_mul_add p d p
    have s4 : p * d = d * p := my_mul_comm p d
    have s5 : d * p + d * p = 2 * (d * p) :=
      Eq.trans (congrArg (fun x => x + d * p) (Eq.symm (my_one_mul (d * p)))) (Eq.symm (my_succ_mul 1 (d * p)))
    exact Eq.trans s1
      (Eq.trans (congrArg (fun x => x + p * (d + p)) s2)
        (Eq.trans (congrArg (fun x => (d * d + d * p) + x) (Eq.trans s3 (congrArg (fun x => x + p * p) s4)))
          (Eq.trans (my_add_assoc (d * d) (d * p) (d * p + p * p))
            (congrArg (fun x => d * d + x)
              (Eq.trans (Eq.symm (my_add_assoc (d * p) (d * p) (p * p)))
                (congrArg (fun x => x + p * p) s5))))))

  -- Part B: d*d + 2*p*(d+p) = (d+p)*(d+p) + p*p
  have hB : d * d + 2 * p * (d + p) = (d + p) * (d + p) + p * p := by
    have b1 : 2 * p * (d + p) = 2 * (p * (d + p)) := my_mul_assoc 2 p (d + p)
    have b2 : p * (d + p) = d * p + p * p :=
      Eq.trans (my_mul_add p d p) (congrArg (fun x => x + p * p) (my_mul_comm p d))
    have b3 : 2 * (d * p + p * p) = 2 * (d * p) + 2 * (p * p) := my_mul_add 2 (d * p) (p * p)
    have b4 : 2 * (p * p) = p * p + p * p :=
      Eq.trans (my_succ_mul 1 (p * p)) (congrArg (fun x => x + p * p) (my_one_mul (p * p)))
    have lhsB : d * d + 2 * p * (d + p) = d * d + (2 * (d * p) + (p * p + p * p)) :=
      congrArg (fun x => d * d + x)
        (Eq.trans b1 (Eq.trans (congrArg (fun x => 2 * x) b2)
          (Eq.trans b3 (congrArg (fun x => 2 * (d * p) + x) b4))))
    have rhsB : (d + p) * (d + p) + p * p = d * d + (2 * (d * p) + (p * p + p * p)) :=
      Eq.trans (congrArg (fun x => x + p * p) sq_dp)
        (Eq.trans (my_add_assoc (d * d) (2 * (d * p) + p * p) (p * p))
          (congrArg (fun x => d * d + x) (my_add_assoc (2 * (d * p)) (p * p) (p * p))))
    exact Eq.trans lhsB (Eq.symm rhsB)

  -- Part A: d*d*((d+p) + 2*p) + 3*p*p*(d+p) = (d+p)^3 + 2*p^3
  -- Notice both sides simplify cleanly to d^3 + 3*d^2*p + 3*d*p^2 + 3*p^3!
  have hA : d * d * ((d + p) + 2 * p) + 3 * p * p * (d + p) =
      (d + p) * (d + p) * (d + p) + 2 * p * p * p := by
    -- Helper: (d+p) + 2*p = d + 3*p
    have dp2p : (d + p) + 2 * p = d + 3 * p :=
      Eq.trans (my_add_assoc d p (2 * p))
        (congrArg (fun x => d + x)
          (Eq.trans (my_add_comm p (2 * p)) (Eq.symm (my_succ_mul 2 p))))
    -- Expand LHS: d*d*(d + 3*p) + 3*p*p*(d + p)
    --   = (d*d*d + 3*d*d*p) + (3*d*p*p + 3*p*p*p)
    have t1 : d * d * (d + 3 * p) = d * d * d + 3 * (d * d * p) :=
      Eq.trans (my_mul_add (d * d) d (3 * p))
        (congrArg (fun x => d * d * d + x)
          (Eq.trans (Eq.symm (my_mul_assoc (d * d) 3 p))
            (Eq.trans (congrArg (fun x => x * p) (my_mul_comm (d * d) 3))
              (my_mul_assoc 3 (d * d) p))))
    have t2 : 3 * p * p * (d + p) = 3 * (d * p * p) + 3 * (p * p * p) :=
      have t2a : 3 * p * p * (d + p) = 3 * p * p * d + 3 * p * p * p := my_mul_add (3 * p * p) d p
      have t2b : 3 * p * p * d = 3 * (d * p * p) :=
        Eq.trans (my_mul_assoc 3 p p |> fun h => congrArg (fun x => x * d) h)
          (Eq.trans (my_mul_assoc 3 (p * p) d)
            (congrArg (fun x => 3 * x)
              (Eq.trans (my_mul_comm (p * p) d) (Eq.symm (my_mul_assoc d p p)))))
      have t2c : 3 * p * p * p = 3 * (p * p * p) :=
        Eq.trans (congrArg (fun x => x * p) (my_mul_assoc 3 p p)) (my_mul_assoc 3 (p * p) p)
      Eq.trans t2a (Eq.trans (congrArg (fun x => x + 3 * p * p * p) t2b)
        (congrArg (fun x => 3 * (d * p * p) + x) t2c))
    have lhsA : d * d * ((d + p) + 2 * p) + 3 * p * p * (d + p) =
        (d * d * d + 3 * (d * d * p)) + (3 * (d * p * p) + 3 * (p * p * p)) :=
      Eq.trans (congrArg (fun x => d * d * x + 3 * p * p * (d + p)) dp2p)
        (Eq.trans (congrArg (fun x => x + 3 * p * p * (d + p)) t1)
          (congrArg (fun x => (d * d * d + 3 * (d * d * p)) + x) t2))
    -- Expand (d+p)^3 = (d*d + (2*(d*p) + p*p))*(d+p):
    have c1 : (d + p) * (d + p) * (d + p) = (d * d + (2 * (d * p) + p * p)) * (d + p) :=
      congrArg (fun x => x * (d + p)) sq_dp
    have c2 : (d * d + (2 * (d * p) + p * p)) * (d + p) =
        d * d * (d + p) + (2 * (d * p) * (d + p) + p * p * (d + p)) :=
      Eq.trans (my_add_mul (d * d) (2 * (d * p) + p * p) (d + p))
        (congrArg (fun x => d * d * (d + p) + x) (my_add_mul (2 * (d * p)) (p * p) (d + p)))
    have c3a : d * d * (d + p) = d * d * d + d * d * p := my_mul_add (d * d) d p
    have c3b : 2 * (d * p) * (d + p) = 2 * (d * d * p) + 2 * (d * p * p) :=
      have u1 : 2 * (d * p) * (d + p) = 2 * (d * p) * d + 2 * (d * p) * p := my_mul_add (2 * (d * p)) d p
      have u2 : 2 * (d * p) * d = 2 * (d * d * p) :=
        Eq.trans (my_mul_assoc 2 (d * p) d)
          (congrArg (fun x => 2 * x)
            (Eq.trans (my_mul_comm (d * p) d) (Eq.symm (my_mul_assoc d d p))))
      have u3 : 2 * (d * p) * p = 2 * (d * p * p) := my_mul_assoc 2 (d * p) p
      Eq.trans u1 (Eq.trans (congrArg (fun x => x + 2 * (d * p) * p) u2)
        (congrArg (fun x => 2 * (d * d * p) + x) u3))
    have c3c : p * p * (d + p) = d * p * p + p * p * p :=
      Eq.trans (my_mul_add (p * p) d p)
        (congrArg (fun x => x + p * p * p)
          (Eq.trans (my_mul_comm (p * p) d) (Eq.symm (my_mul_assoc d p p))))
    have c_mid : (d + p) * (d + p) * (d + p) =
        (d * d * d + 3 * (d * d * p)) + (3 * (d * p * p) + p * p * p) := by
      have m1 : (d + p) * (d + p) * (d + p) =
          (d * d * d + d * d * p) + ((2 * (d * d * p) + 2 * (d * p * p)) + (d * p * p + p * p * p)) :=
        Eq.trans c1 (Eq.trans c2
          (Eq.trans (congrArg (fun x => x + (2 * (d * p) * (d + p) + p * p * (d + p))) c3a)
            (congrArg (fun x => (d * d * d + d * d * p) + x)
              (Eq.trans (congrArg (fun x => x + p * p * (d + p)) c3b)
                (congrArg (fun x => (2 * (d * d * p) + 2 * (d * p * p)) + x) c3c)))))
      have m2 : (2 * (d * d * p) + 2 * (d * p * p)) + (d * p * p + p * p * p) =
          2 * (d * d * p) + (3 * (d * p * p) + p * p * p) :=
        Eq.trans (my_add_assoc (2 * (d * d * p)) (2 * (d * p * p)) (d * p * p + p * p * p))
          (congrArg (fun x => 2 * (d * d * p) + x)
            (Eq.trans (Eq.symm (my_add_assoc (2 * (d * p * p)) (d * p * p) (p * p * p)))
              (congrArg (fun x => x + p * p * p) (Eq.symm (my_succ_mul 2 (d * p * p))))))
      have m3 : (d * d * d + d * d * p) + (2 * (d * d * p) + (3 * (d * p * p) + p * p * p)) =
          (d * d * d + 3 * (d * d * p)) + (3 * (d * p * p) + p * p * p) :=
        Eq.trans (my_add_assoc (d * d * d) (d * d * p) (2 * (d * d * p) + (3 * (d * p * p) + p * p * p)))
          (Eq.trans (congrArg (fun x => d * d * d + x)
            (Eq.trans (Eq.symm (my_add_assoc (d * d * p) (2 * (d * d * p)) (3 * (d * p * p) + p * p * p)))
              (congrArg (fun x => x + (3 * (d * p * p) + p * p * p))
                (Eq.trans (my_add_comm (d * d * p) (2 * (d * d * p))) (Eq.symm (my_succ_mul 2 (d * d * p)))))))
            (Eq.symm (my_add_assoc (d * d * d) (3 * (d * d * p)) (3 * (d * p * p) + p * p * p))))
      exact Eq.trans m1 (Eq.trans (congrArg (fun x => (d * d * d + d * d * p) + x) m2) m3)
    have two_p3 : 2 * p * p * p = 2 * (p * p * p) :=
      Eq.trans (congrArg (fun x => x * p) (my_mul_assoc 2 p p)) (my_mul_assoc 2 (p * p) p)
    have p3_sum : p * p * p + 2 * (p * p * p) = 3 * (p * p * p) :=
      Eq.trans (my_add_comm (p * p * p) (2 * (p * p * p))) (Eq.symm (my_succ_mul 2 (p * p * p)))
    have rhsA : (d + p) * (d + p) * (d + p) + 2 * p * p * p =
        (d * d * d + 3 * (d * d * p)) + (3 * (d * p * p) + 3 * (p * p * p)) :=
      Eq.trans (congrArg (fun x => x + 2 * p * p * p) c_mid)
        (Eq.trans (congrArg (fun x => ((d * d * d + 3 * (d * d * p)) + (3 * (d * p * p) + p * p * p)) + x) two_p3)
          (Eq.trans (my_add_assoc (d * d * d + 3 * (d * d * p)) (3 * (d * p * p) + p * p * p) (2 * (p * p * p)))
            (congrArg (fun x => (d * d * d + 3 * (d * d * p)) + x)
              (Eq.trans (my_add_assoc (3 * (d * p * p)) (p * p * p) (2 * (p * p * p)))
                (congrArg (fun x => 3 * (d * p * p) + x) p3_sum)))))
    exact Eq.trans lhsA (Eq.symm rhsA)

  exact And.intro hA hB
