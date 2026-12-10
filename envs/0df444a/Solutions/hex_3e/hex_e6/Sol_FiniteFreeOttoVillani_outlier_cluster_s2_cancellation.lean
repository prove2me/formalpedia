-- Prove2me | solution 1 for FiniteFreeOttoVillani.outlier_cluster_s2_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:02:42.379288+00:00
-- url     : https://prove2.me/submissions/935d4f6d-cc79-4273-bb51-e52b50c455a0

theorem solution (d u v : Int) :
    (d * (v * v) - (d - 2) * (u * u)) * (u * u)
      + (d - 2) * ((u * u - v * v) * (u * u - v * v))
      = (v * v) * ((d - 2) * (v * v) + (4 - d) * (u * u)) := by
  have h1 : ∀ a b : Int, (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
    intro a b
    simp only [Int.sub_mul, Int.mul_sub]
    have hc : b * a = a * b := Int.mul_comm b a
    rw [hc]
    omega
  rw [h1 (u * u) (v * v)]
  simp only [Int.mul_add, Int.sub_mul, Int.mul_sub]
  have hu2v2 : v * v * (u * u) = u * u * (v * v) := Int.mul_comm (v * v) (u * u)
  have hduu : d * (u * u) * (u * u) = d * (u * u * (u * u)) := Int.mul_assoc d (u * u) (u * u)
  have h2uu : 2 * (u * u) * (u * u) = 2 * (u * u * (u * u)) := Int.mul_assoc 2 (u * u) (u * u)
  have hduv : d * (v * v) * (u * u) = d * (u * u * (v * v)) := by
    rw [Int.mul_assoc d (v * v) (u * u), hu2v2]
  have h2uv : d * (2 * (u * u * (v * v))) = 2 * (d * (u * u * (v * v))) := by
    rw [← Int.mul_assoc, Int.mul_comm d 2, Int.mul_assoc]
  have hvv1 : v * v * (d * (v * v)) = d * (v * v * (v * v)) := by
    rw [← Int.mul_assoc, Int.mul_comm (v * v) d, Int.mul_assoc]
  have hvv2 : v * v * (2 * (v * v)) = 2 * (v * v * (v * v)) := by
    rw [← Int.mul_assoc, Int.mul_comm (v * v) 2, Int.mul_assoc]
  have hvv3 : v * v * (4 * (u * u)) = 4 * (u * u * (v * v)) := by
    rw [← Int.mul_assoc, Int.mul_comm (v * v) 4, Int.mul_assoc, hu2v2]
  have hvv4 : v * v * (d * (u * u)) = d * (u * u * (v * v)) := by
    rw [← Int.mul_assoc, Int.mul_comm (v * v) d, Int.mul_assoc, hu2v2]
  rw [hduu, h2uu, hduv, h2uv, hvv1, hvv2, hvv3, hvv4]
  omega
